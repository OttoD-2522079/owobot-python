from __future__ import annotations

from contextlib import redirect_stdout
from datetime import datetime, timezone
import hashlib
import hmac
import io
import os
from pathlib import Path
import re
import secrets
import shlex
import shutil
import sqlite3
import threading
import time

from flask import Flask, jsonify, request

import yxqbot1_BAD

yxqbot1_BAD.SERVER_MODE = True

app = Flask(__name__)

DATA_DIR = Path(os.environ.get("YXQ_DATA_DIR", "server_data"))
USERS_DIR = DATA_DIR / "users"
HUB_DB_PATH = DATA_DIR / "global_hub.db"

ONLINE_WINDOW_SECS = 300  # 5 minutes

_USERNAME_RE = re.compile(r"^[a-zA-Z0-9_-]{3,20}$")
_SAFE_DB_STEM_RE = re.compile(r"^[a-zA-Z0-9_-]{1,100}$")
_LOCK = threading.RLock()
_SESSION_META: dict[str, dict] = {}


def _now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


def _make_db_filename(username: str) -> str:
    """Return a safe database filename for any username (including arbitrary admin-renamed ones)."""
    if _SAFE_DB_STEM_RE.match(username):
        return f"{username}.db"
    safe_prefix = re.sub(r"[^a-zA-Z0-9_-]", "_", username)[:48].strip("_") or "user"
    digest = hashlib.sha256(username.encode("utf-8")).hexdigest()[:12]
    return f"{safe_prefix}_{digest}.db"


def _user_db_path(conn: sqlite3.Connection, username: str) -> Path:
    row = conn.execute("SELECT db_file FROM users WHERE username = ?", (username,)).fetchone()
    if row and row["db_file"]:
        return USERS_DIR / row["db_file"]
    return USERS_DIR / f"{username}.db"


def _get_hub_conn() -> sqlite3.Connection:
    DATA_DIR.mkdir(parents=True, exist_ok=True)
    USERS_DIR.mkdir(parents=True, exist_ok=True)
    conn = sqlite3.connect(str(HUB_DB_PATH), timeout=30.0)
    conn.row_factory = sqlite3.Row
    conn.execute("PRAGMA journal_mode = DELETE")
    conn.execute("PRAGMA synchronous = NORMAL")
    return conn


def _init_hub_db() -> None:
    conn = _get_hub_conn()
    try:
        with conn:
            conn.executescript(
                """
                CREATE TABLE IF NOT EXISTS users (
                    username TEXT PRIMARY KEY,
                    display_name TEXT NOT NULL,
                    pw_salt BLOB NOT NULL,
                    pw_hash BLOB NOT NULL,
                    token TEXT UNIQUE NOT NULL,
                    created_at TEXT NOT NULL,
                    last_seen TEXT NOT NULL,
                    last_seen_ts REAL NOT NULL,
                    db_file TEXT
                );
                CREATE TABLE IF NOT EXISTS leaderboard (
                    username TEXT PRIMARY KEY,
                    display_name TEXT NOT NULL,
                    coins INTEGER NOT NULL DEFAULT 0,
                    zoo_points INTEGER NOT NULL DEFAULT 0,
                    discovered INTEGER NOT NULL DEFAULT 0,
                    wins INTEGER NOT NULL DEFAULT 0,
                    losses INTEGER NOT NULL DEFAULT 0,
                    hunts INTEGER NOT NULL DEFAULT 0,
                    max_streak INTEGER NOT NULL DEFAULT 0,
                    tower_best INTEGER NOT NULL DEFAULT 0,
                    ascensions INTEGER NOT NULL DEFAULT 0,
                    awakened_count INTEGER NOT NULL DEFAULT 0,
                    raids_defeated INTEGER NOT NULL DEFAULT 0,
                    pvp_wins INTEGER NOT NULL DEFAULT 0,
                    pvp_losses INTEGER NOT NULL DEFAULT 0,
                    team_json TEXT NOT NULL DEFAULT '[]',
                    updated_at TEXT NOT NULL
                );
                CREATE TABLE IF NOT EXISTS global_raid (
                    id INTEGER PRIMARY KEY,
                    tier INTEGER NOT NULL,
                    boss TEXT NOT NULL,
                    hp INTEGER NOT NULL,
                    max_hp INTEGER NOT NULL,
                    total_dmg INTEGER NOT NULL,
                    attacks INTEGER NOT NULL,
                    last_killer TEXT NOT NULL DEFAULT 'None'
                );
                CREATE TABLE IF NOT EXISTS pvp_history (
                    id INTEGER PRIMARY KEY AUTOINCREMENT,
                    challenger TEXT NOT NULL,
                    opponent TEXT NOT NULL,
                    winner TEXT NOT NULL,
                    rounds INTEGER NOT NULL,
                    played_at TEXT NOT NULL
                );
                """
            )
            user_cols = {r["name"] for r in conn.execute("PRAGMA table_info(users)").fetchall()}
            if "db_file" not in user_cols:
                conn.execute("ALTER TABLE users ADD COLUMN db_file TEXT")

            existing_cols = {
                r["name"] for r in conn.execute("PRAGMA table_info(leaderboard)").fetchall()
            }
            if "pvp_wins" not in existing_cols:
                conn.execute("ALTER TABLE leaderboard ADD COLUMN pvp_wins INTEGER NOT NULL DEFAULT 0")
            if "pvp_losses" not in existing_cols:
                conn.execute("ALTER TABLE leaderboard ADD COLUMN pvp_losses INTEGER NOT NULL DEFAULT 0")

            row = conn.execute("SELECT id FROM global_raid WHERE id = 1").fetchone()
            if not row:
                initial = yxqbot1_BAD._spawn_raid_boss(1)
                conn.execute(
                    "INSERT INTO global_raid (id, tier, boss, hp, max_hp, total_dmg, attacks, last_killer) "
                    "VALUES (1, ?, ?, ?, ?, 0, 0, 'None')",
                    (initial["tier"], initial["boss"], initial["hp"], initial["max_hp"]),
                )
    finally:
        conn.close()


def _hash_password(password: str, salt: bytes | None = None) -> tuple[bytes, bytes]:
    if salt is None:
        salt = secrets.token_bytes(16)
    digest = hashlib.pbkdf2_hmac("sha256", password.encode("utf-8"), salt, 200_000)
    return salt, digest


def _load_global_raid(conn: sqlite3.Connection) -> dict:
    row = conn.execute(
        "SELECT tier, boss, hp, max_hp, total_dmg, attacks, last_killer FROM global_raid WHERE id = 1"
    ).fetchone()
    return {
        "tier": row["tier"],
        "boss": row["boss"],
        "hp": row["hp"],
        "max_hp": row["max_hp"],
        "total_dmg": row["total_dmg"],
        "attacks": row["attacks"],
        "last_killer": row["last_killer"],
    }


def _save_global_raid(conn: sqlite3.Connection, state: dict, killer_name: str | None = None) -> None:
    with conn:
        if killer_name:
            conn.execute(
                "UPDATE global_raid SET tier=?, boss=?, hp=?, max_hp=?, total_dmg=?, attacks=?, last_killer=? WHERE id = 1",
                (
                    state["tier"],
                    state["boss"],
                    state["hp"],
                    state["max_hp"],
                    state["total_dmg"],
                    state["attacks"],
                    killer_name,
                ),
            )
        else:
            conn.execute(
                "UPDATE global_raid SET tier=?, boss=?, hp=?, max_hp=?, total_dmg=?, attacks=? WHERE id = 1",
                (
                    state["tier"],
                    state["boss"],
                    state["hp"],
                    state["max_hp"],
                    state["total_dmg"],
                    state["attacks"],
                ),
            )


def _sync_user_leaderboard(conn: sqlite3.Connection, username: str, display_name: str) -> None:
    zp = yxqbot1_BAD._calc_total_zoo_points()
    discovered = sum(1 for a in yxqbot1_BAD.all_animals if yxqbot1_BAD.lifetime_caught.get(a, 0) > 0)
    now_str = _now_iso()
    with conn:
        conn.execute(
            """
            INSERT INTO leaderboard (
                username, display_name, coins, zoo_points, discovered,
                wins, losses, hunts, max_streak, tower_best,
                ascensions, awakened_count, raids_defeated, team_json, updated_at
            ) VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, ?, '[]', ?)
            ON CONFLICT(username) DO UPDATE SET
                display_name = excluded.display_name,
                coins = excluded.coins,
                zoo_points = excluded.zoo_points,
                discovered = excluded.discovered,
                wins = excluded.wins,
                losses = excluded.losses,
                hunts = excluded.hunts,
                max_streak = excluded.max_streak,
                tower_best = excluded.tower_best,
                ascensions = excluded.ascensions,
                awakened_count = excluded.awakened_count,
                raids_defeated = excluded.raids_defeated,
                updated_at = excluded.updated_at
            """,
            (
                username,
                display_name,
                int(yxqbot1_BAD.coins),
                int(zp),
                int(discovered),
                int(yxqbot1_BAD.wins),
                int(yxqbot1_BAD.losses),
                int(yxqbot1_BAD.hunts),
                int(yxqbot1_BAD.max_streak),
                int(yxqbot1_BAD.tower_best),
                int(yxqbot1_BAD.ascensions),
                len(yxqbot1_BAD.awakened),
                int(yxqbot1_BAD.raids_defeated),
                now_str,
            ),
        )


def _render_leaderboard(conn: sqlite3.Connection, metric_arg: str, current_user: str) -> str:
    metrics = {
        "zoo":    ("zoo_points",     "Zoo Points"),
        "zp":     ("zoo_points",     "Zoo Points"),
        "coins":  ("coins",          "Coins"),
        "bal":    ("coins",          "Coins"),
        "wins":   ("wins",           "Battle Wins"),
        "pvp":    ("pvp_wins",       "PvP Wins"),
        "streak": ("max_streak",     "Max Streak"),
        "tower":  ("tower_best",     "Abyss Tower Floor"),
        "abyss":  ("tower_best",     "Abyss Tower Floor"),
        "ascend": ("ascensions",     "Ascensions"),
        "raids":  ("raids_defeated", "World Raids Slain"),
    }
    key = metric_arg.strip().lower() or "zoo"
    if key not in metrics:
        return (
            f"Unknown leaderboard category '{key}'. "
            f"Options: zoo, coins, wins, pvp, streak, tower, ascend, raids"
        )

    col, label = metrics[key]
    rows = conn.execute(
        f"SELECT username, display_name, {col} AS val, zoo_points, wins "
        f"FROM leaderboard ORDER BY {col} DESC, zoo_points DESC LIMIT 15"
    ).fetchall()

    lines = [
        f"Category: {yxqbot1_BAD.YELLOW}{label}{yxqbot1_BAD.RESET}  |  Switch: 'yxq lb <zoo|coins|wins|pvp|streak|tower|ascend|raids>'",
        f"{yxqbot1_BAD.grey}{'─' * 70}{yxqbot1_BAD.RESET}",
    ]
    if not rows:
        lines.append("No players ranked yet!")
    else:
        for rank, r in enumerate(rows, 1):
            medal = (
                f"{yxqbot1_BAD.GOLD}#1 {yxqbot1_BAD.RESET}" if rank == 1
                else (f"{yxqbot1_BAD.CYAN}#2 {yxqbot1_BAD.RESET}" if rank == 2
                else (f"{yxqbot1_BAD.YELLOW}#3 {yxqbot1_BAD.RESET}" if rank == 3 else f"#{rank:<2}"))
            )
            you_tag = f" {yxqbot1_BAD.GREEN}(YOU){yxqbot1_BAD.RESET}" if r["username"] == current_user else ""
            lines.append(
                f"{medal} {r['display_name']:<18} : {yxqbot1_BAD.BOLD}{r['val']:>15,}{yxqbot1_BAD.RESET} {label}{you_tag}"
            )

    all_ranked = conn.execute(
        f"SELECT username, {col} AS val FROM leaderboard ORDER BY {col} DESC, zoo_points DESC"
    ).fetchall()
    for idx, r in enumerate(all_ranked, 1):
        if r["username"] == current_user and idx > 15:
            lines.append(f"{yxqbot1_BAD.grey}{'─' * 70}{yxqbot1_BAD.RESET}")
            lines.append(f"Your Rank: #{idx} ({r['val']:,} {label})")
            break

    return yxqbot1_BAD.render_frame(f"Global Leaderboard — {label}", lines)


def _render_inspect(conn: sqlite3.Connection, target_raw: str) -> str:
    target = target_raw.strip().lower()
    if not target:
        return "Usage: 'yxq inspect <username>' (or 'yxq who <username>')"

    row = conn.execute(
        "SELECT l.*, u.last_seen, u.last_seen_ts FROM leaderboard l "
        "JOIN users u ON u.username = l.username WHERE l.username = ?",
        (target,),
    ).fetchone()
    if not row:
        return f"Player '{target_raw.strip()}' not found. Use 'yxq players' to see registered players."

    online = (time.time() - row["last_seen_ts"]) < ONLINE_WINDOW_SECS
    status = f"{yxqbot1_BAD.GREEN}● ONLINE{yxqbot1_BAD.RESET}" if online else f"{yxqbot1_BAD.grey}○ Last seen {row['last_seen']}{yxqbot1_BAD.RESET}"
    wlr = row["wins"] if row["losses"] == 0 else round(row["wins"] / row["losses"], 2)
    pvp_w, pvp_l = row["pvp_wins"], row["pvp_losses"]

    lines = [
        f"Player:         {yxqbot1_BAD.BOLD}{row['display_name']}{yxqbot1_BAD.RESET}  ({status})",
        f"Zoo Points:     {yxqbot1_BAD.CYAN}{row['zoo_points']:,}{yxqbot1_BAD.RESET}  |  Discovered: {row['discovered']}/{len(yxqbot1_BAD.all_animals)}",
        f"Coins:          {yxqbot1_BAD.YELLOW}{row['coins']:,}{yxqbot1_BAD.RESET}",
        f"PvE Battles:    {row['wins']:,}W / {row['losses']:,}L (W/L: {wlr})  |  Max Streak: {row['max_streak']}",
        f"PvP Record:     {pvp_w:,}W / {pvp_l:,}L",
        f"Hunts:          {row['hunts']:,}  |  Awakened Species: {row['awakened_count']}",
        f"Abyss Tower:    Best Floor {row['tower_best']:,}  |  Ascensions: {row['ascensions']:,}  |  Raids Slain: {row['raids_defeated']:,}",
    ]
    return yxqbot1_BAD.render_frame(f"Player Profile — {row['display_name']}", lines)


def _render_players(conn: sqlite3.Connection) -> str:
    rows = conn.execute(
        """
        SELECT u.display_name, u.last_seen, u.last_seen_ts,
               COALESCE(l.zoo_points, 0) AS zoo_points,
               COALESCE(l.wins, 0) AS wins,
               COALESCE(l.pvp_wins, 0) AS pvp_wins
        FROM users u
        LEFT JOIN leaderboard l ON l.username = u.username
        ORDER BY u.last_seen_ts DESC
        LIMIT 30
        """
    ).fetchall()
    now_ts = time.time()
    lines = [
        f"Registered Players: {len(rows)}",
        f"{yxqbot1_BAD.grey}{'─' * 72}{yxqbot1_BAD.RESET}",
    ]
    for r in rows:
        is_on = (now_ts - r["last_seen_ts"]) < ONLINE_WINDOW_SECS
        dot = f"{yxqbot1_BAD.GREEN}● ONLINE {yxqbot1_BAD.RESET}" if is_on else f"{yxqbot1_BAD.grey}○ Offline{yxqbot1_BAD.RESET}"
        lines.append(
            f"{dot} {r['display_name']:<18} | ZP: {r['zoo_points']:>12,} | PvP W: {r['pvp_wins']:>4,} | {r['last_seen']}"
        )
    lines.append(f"{yxqbot1_BAD.grey}{'─' * 72}{yxqbot1_BAD.RESET}")
    lines.append("Tip: 'yxq inspect <user>' to view stats | 'yxq pvp <user>' to battle an online player!")
    return yxqbot1_BAD.render_frame("Server Players", lines)


def _load_player_for_pvp(conn: sqlite3.Connection, username: str, display_name: str) -> tuple[list[list], float, str]:
    """Loads a user's SQLite save and builds their live combat units, crit lab bonus, and battle speed."""
    user_db = _user_db_path(conn, username)
    yxqbot1_BAD.close_db()
    yxqbot1_BAD._reset_state()
    yxqbot1_BAD.DB_FILE = str(user_db)
    yxqbot1_BAD._current_profile = display_name
    yxqbot1_BAD.init_db()
    yxqbot1_BAD.load_game()

    active = [(idx, animal) for idx, animal in enumerate(yxqbot1_BAD.team, 1) if animal is not None]
    units = yxqbot1_BAD._build_player_units(active) if active else []
    crit_lab = yxqbot1_BAD.research_lab.get("crit_dmg", 0) * 0.05
    speed_mode = yxqbot1_BAD.settings.get("battle_speed", "normal")
    yxqbot1_BAD.close_db()
    return units, crit_lab, speed_mode


def _render_pvp_lobby(conn: sqlite3.Connection, username: str, display_name: str) -> str:
    now_ts = time.time()
    online_rows = conn.execute(
        "SELECT username, display_name, last_seen_ts FROM users WHERE username != ? ORDER BY last_seen_ts DESC",
        (username,),
    ).fetchall()
    online_opponents = [
        r["display_name"] for r in online_rows if (now_ts - r["last_seen_ts"]) < ONLINE_WINDOW_SECS
    ]

    me = conn.execute(
        "SELECT pvp_wins, pvp_losses FROM leaderboard WHERE username = ?", (username,)
    ).fetchone()
    pvp_w = me["pvp_wins"] if me else 0
    pvp_l = me["pvp_losses"] if me else 0

    lines = [
        f"Your PvP Record: {yxqbot1_BAD.GREEN}{pvp_w:,}W{yxqbot1_BAD.RESET} / {yxqbot1_BAD.RED}{pvp_l:,}L{yxqbot1_BAD.RESET}",
        f"Online Opponents ({len(online_opponents)}): "
        + (", ".join(online_opponents) if online_opponents else f"{yxqbot1_BAD.grey}None right now{yxqbot1_BAD.RESET}"),
        f"{yxqbot1_BAD.grey}{'─' * 66}{yxqbot1_BAD.RESET}",
        f"{yxqbot1_BAD.BOLD}Recent PvP Matches:{yxqbot1_BAD.RESET}",
    ]

    history = conn.execute(
        "SELECT challenger, opponent, winner, rounds, played_at FROM pvp_history "
        "WHERE lower(challenger) = ? OR lower(opponent) = ? ORDER BY id DESC LIMIT 5",
        (username, username),
    ).fetchall()
    if not history:
        lines.append(f"  {yxqbot1_BAD.grey}No PvP matches played yet.{yxqbot1_BAD.RESET}")
    else:
        for h in history:
            lines.append(
                f"  [{h['played_at']}] {h['challenger']} vs {h['opponent']} → "
                f"{yxqbot1_BAD.YELLOW}{h['winner']}{yxqbot1_BAD.RESET} won ({h['rounds']} rounds)"
            )

    lines.append(f"{yxqbot1_BAD.grey}{'─' * 66}{yxqbot1_BAD.RESET}")
    lines.append("Usage: 'yxq pvp <username>' (or 'yxq battle <username>')")
    return yxqbot1_BAD.render_frame("Online PvP Arena", lines)


def _run_pvp_battle(conn: sqlite3.Connection, username: str, display_name: str, target_raw: str) -> str:
    target_clean = target_raw.strip()
    if not target_clean:
        return _render_pvp_lobby(conn, username, display_name)

    target_user = target_clean.lower()
    if target_user == username:
        return "You can't battle yourself! Challenge another online player instead."

    target_row = conn.execute(
        "SELECT username, display_name, last_seen_ts FROM users WHERE username = ?",
        (target_user,),
    ).fetchone()
    if not target_row:
        return f"Player '{target_clean}' not found. Use 'yxq players' to see who's online."

    if (time.time() - target_row["last_seen_ts"]) >= ONLINE_WINDOW_SECS:
        return (
            f"{target_row['display_name']} is currently offline! "
            f"You can only battle online players (check 'yxq players')."
        )

    opp_name = target_row["display_name"]
    pteam, p_crit_lab, speed_mode = _load_player_for_pvp(conn, username, display_name)
    if not pteam:
        return "You need at least one animal on your team to battle! Use 'yxqtm 1 <animal>'."

    eteam, e_crit_lab, _ = _load_player_for_pvp(conn, target_user, opp_name)
    if not eteam:
        return f"{opp_name} doesn't have any animals on their team yet!"

    is_instant = (speed_mode == "instant")
    banner = f" {yxqbot1_BAD.CYAN}{yxqbot1_BAD.BOLD}======= PvP BATTLE: {display_name} vs {opp_name} ======={yxqbot1_BAD.RESET}"
    header_lines = [
        banner,
        yxqbot1_BAD.render_frame(
            f"{display_name}'s team",
            [
                f"Slot {p[0]}: {p[7]}{p[1]:<10}{yxqbot1_BAD.RESET} (Lv.{p[2]}) {yxqbot1_BAD._hp_bar(p[3], p[4])} {p[3] / 10} HP | {p[5] / 10} STR | Gear: {p[12]}"
                for p in pteam
            ],
        ),
        yxqbot1_BAD.render_frame(
            f"{opp_name}'s team",
            [
                f"Slot {e[0]}: {e[7]}{e[1]:<10}{yxqbot1_BAD.RESET} (Lv.{e[2]}) {yxqbot1_BAD._hp_bar(e[3], e[4])} {e[3] / 10} HP | {e[5] / 10} STR | Gear: {e[12]}"
                for e in eteam
            ],
        ),
    ]

    buf = io.StringIO()
    with redirect_stdout(buf):
        print("\n".join(header_lines))
        player_won, rounds_elapsed, _ = yxqbot1_BAD._run_combat(
            pteam,
            eteam,
            is_instant=is_instant,
            delay=0.0,
            is_boss=False,
            p_crit_lab=p_crit_lab,
            e_crit_lab=e_crit_lab,
            p_label=f"{display_name}'s",
            e_label=f"{opp_name}'s",
            p_team_title=f"{display_name}'s team",
            e_team_title=f"{opp_name}'s team",
        )

    winner_user = username if player_won else target_user
    loser_user = target_user if player_won else username
    winner_name = display_name if player_won else opp_name

    with conn:
        conn.execute(
            "UPDATE leaderboard SET pvp_wins = pvp_wins + 1 WHERE username = ?",
            (winner_user,),
        )
        conn.execute(
            "UPDATE leaderboard SET pvp_losses = pvp_losses + 1 WHERE username = ?",
            (loser_user,),
        )
        conn.execute(
            "INSERT INTO pvp_history (challenger, opponent, winner, rounds, played_at) VALUES (?, ?, ?, ?, ?)",
            (display_name, opp_name, winner_name, rounds_elapsed, _now_iso()),
        )

    out_lines = [buf.getvalue().rstrip("\n")]
    if player_won:
        out_lines.append(
            f"{yxqbot1_BAD.GREEN}{yxqbot1_BAD.BOLD}VICTORY!{yxqbot1_BAD.RESET} You defeated {yxqbot1_BAD.BOLD}{opp_name}{yxqbot1_BAD.RESET} in {rounds_elapsed} round(s)!"
        )
    else:
        out_lines.append(
            f"{yxqbot1_BAD.RED}{yxqbot1_BAD.BOLD}DEFEAT!{yxqbot1_BAD.RESET} {yxqbot1_BAD.BOLD}{opp_name}{yxqbot1_BAD.RESET} defeated your team in {rounds_elapsed} round(s)!"
        )
    out_lines.append(f"{yxqbot1_BAD.grey}(PvP matches track separately under 'yxq lb pvp' and never affect your PvE streak.){yxqbot1_BAD.RESET}")
    return "\n".join(out_lines)


# ADMIN ACCOUNT MANAGEMENT (SERVER-LEVEL) #######################################
def _parse_two_args(arg_str: str) -> tuple[str | None, str | None]:
    s = arg_str.strip()
    if not s:
        return None, None
    try:
        tokens = shlex.split(s)
    except ValueError:
        tokens = s.split(maxsplit=1)
    if len(tokens) < 2:
        return None, None
    if len(tokens) == 2:
        return tokens[0], tokens[1]
    return tokens[0], " ".join(tokens[1:])


def _admin_help() -> str:
    lines = (
        f"{yxqbot1_BAD.BOLD}Server Admin Account Commands:{yxqbot1_BAD.RESET}",
        "  admin users                           : List all accounts & DB files",
        "  admin delete <username>               : Permanently delete account & DB",
        "  admin rename <old> <new>              : Rename account & DB (no length/char limits!)",
        "                                          Tip: wrap names with spaces in quotes",
        "  admin resetpw <username> <new_pw>     : Reset a player's password",
        "  admin help                            : Show this admin command list",
        f"{yxqbot1_BAD.grey}{'─' * 66}{yxqbot1_BAD.RESET}",
        f"{yxqbot1_BAD.BOLD}Bot Admin Commands (also active in admin mode):{yxqbot1_BAD.RESET}",
        "  8 | 10k/100k/1m/10m | b10k/b100k/b1m | c | cb | adminoff",
    )
    return yxqbot1_BAD.render_frame("Admin Commands", lines)


def _admin_list_users(conn: sqlite3.Connection) -> str:
    rows = conn.execute(
        "SELECT username, display_name, db_file, last_seen, last_seen_ts FROM users ORDER BY created_at ASC"
    ).fetchall()
    now_ts = time.time()
    lines = [
        f"Total Accounts: {len(rows)}",
        f"{yxqbot1_BAD.grey}{'─' * 76}{yxqbot1_BAD.RESET}",
    ]
    for r in rows:
        is_on = (now_ts - r["last_seen_ts"]) < ONLINE_WINDOW_SECS
        dot = f"{yxqbot1_BAD.GREEN}●{yxqbot1_BAD.RESET}" if is_on else f"{yxqbot1_BAD.grey}○{yxqbot1_BAD.RESET}"
        dbf = r["db_file"] or f"{r['username']}.db"
        lines.append(f"{dot} {r['display_name']} (id: {r['username']}) | db: {dbf} | {r['last_seen']}")
    return yxqbot1_BAD.render_frame("Admin — All Accounts", lines)


def _admin_delete_account(conn: sqlite3.Connection, target_raw: str) -> tuple[str, bool]:
    target = target_raw.strip()
    if len(target) >= 2 and target[0] == target[-1] and target[0] in ("'", '"'):
        target = target[1:-1]
    if not target:
        return "Usage: admin delete <username>", False

    key = target.lower()
    row = conn.execute(
        "SELECT username, display_name, db_file FROM users WHERE username = ?", (key,)
    ).fetchone()
    if not row:
        return f"{yxqbot1_BAD.RED}Account '{target}' not found.{yxqbot1_BAD.RESET}", False

    db_path = USERS_DIR / (row["db_file"] or f"{row['username']}.db")
    yxqbot1_BAD.close_db()

    with conn:
        conn.execute("DELETE FROM users WHERE username = ?", (key,))
        conn.execute("DELETE FROM leaderboard WHERE username = ?", (key,))

    _SESSION_META.pop(key, None)

    removed_files = 0
    for suffix in ("", "-wal", "-shm"):
        p = Path(f"{db_path}{suffix}")
        if p.exists():
            p.unlink()
            removed_files += 1

    return (
        f"{yxqbot1_BAD.GREEN}Deleted account '{yxqbot1_BAD.BOLD}{row['display_name']}{yxqbot1_BAD.RESET}{yxqbot1_BAD.GREEN}' "
        f"(removed {removed_files} database file(s)).{yxqbot1_BAD.RESET}",
        True,
    )


def _admin_rename_account(
    conn: sqlite3.Connection, args_str: str, actor_username: str
) -> tuple[str, str | None, str | None]:
    old_raw, new_raw = _parse_two_args(args_str)
    if not old_raw or not new_raw:
        return 'Usage: admin rename <old_username> <new_username> (use quotes if a name has spaces)', None, None

    old_key = old_raw.strip().lower()
    new_display = new_raw.strip()
    if not new_display:
        return f"{yxqbot1_BAD.RED}New username cannot be empty.{yxqbot1_BAD.RESET}", None, None
    new_key = new_display.lower()

    row = conn.execute(
        "SELECT username, display_name, db_file FROM users WHERE username = ?", (old_key,)
    ).fetchone()
    if not row:
        return f"{yxqbot1_BAD.RED}Account '{old_raw}' not found.{yxqbot1_BAD.RESET}", None, None

    if new_key != old_key:
        taken = conn.execute("SELECT 1 FROM users WHERE username = ?", (new_key,)).fetchone()
        if taken:
            return f"{yxqbot1_BAD.RED}Username '{new_display}' is already taken.{yxqbot1_BAD.RESET}", None, None

    old_db_name = row["db_file"] or f"{row['username']}.db"
    new_db_name = _make_db_filename(new_key)
    old_db_path = USERS_DIR / old_db_name
    new_db_path = USERS_DIR / new_db_name

    yxqbot1_BAD.close_db()

    if old_db_path != new_db_path:
        for suffix in ("", "-wal", "-shm"):
            src = Path(f"{old_db_path}{suffix}")
            dst = Path(f"{new_db_path}{suffix}")
            if src.exists():
                if dst.exists():
                    dst.unlink()
                shutil.move(str(src), str(dst))

    old_display = row["display_name"]
    with conn:
        conn.execute(
            "UPDATE users SET username = ?, display_name = ?, db_file = ? WHERE username = ?",
            (new_key, new_display, new_db_name, old_key),
        )
        conn.execute(
            "UPDATE leaderboard SET username = ?, display_name = ? WHERE username = ?",
            (new_key, new_display, old_key),
        )
        conn.execute(
            "UPDATE pvp_history SET challenger = ? WHERE lower(challenger) = ?",
            (new_display, old_key),
        )
        conn.execute(
            "UPDATE pvp_history SET opponent = ? WHERE lower(opponent) = ?",
            (new_display, old_key),
        )
        conn.execute(
            "UPDATE pvp_history SET winner = ? WHERE lower(winner) = ?",
            (new_display, old_key),
        )
        conn.execute(
            "UPDATE global_raid SET last_killer = ? WHERE lower(last_killer) = ?",
            (new_display, old_key),
        )

    if old_key != new_key and old_key in _SESSION_META:
        _SESSION_META[new_key] = _SESSION_META.pop(old_key)

    msg = (
        f"{yxqbot1_BAD.GREEN}Renamed account '{yxqbot1_BAD.BOLD}{old_display}{yxqbot1_BAD.RESET}{yxqbot1_BAD.GREEN}' "
        f"➝ '{yxqbot1_BAD.BOLD}{new_display}{yxqbot1_BAD.RESET}{yxqbot1_BAD.GREEN}' (db: {new_db_name}).{yxqbot1_BAD.RESET}"
    )
    if old_key == actor_username:
        return msg, new_key, new_display
    return msg, None, None


def _admin_reset_password(conn: sqlite3.Connection, args_str: str) -> str:
    target_raw, new_pw = _parse_two_args(args_str)
    if not target_raw or not new_pw:
        return "Usage: admin resetpw <username> <new_password>"

    key = target_raw.strip().lower()
    row = conn.execute("SELECT display_name FROM users WHERE username = ?", (key,)).fetchone()
    if not row:
        return f"{yxqbot1_BAD.RED}Account '{target_raw}' not found.{yxqbot1_BAD.RESET}"

    salt, pw_hash = _hash_password(new_pw)
    new_token = secrets.token_urlsafe(32)
    with conn:
        conn.execute(
            "UPDATE users SET pw_salt = ?, pw_hash = ?, token = ? WHERE username = ?",
            (salt, pw_hash, new_token, key),
        )
    return (
        f"{yxqbot1_BAD.GREEN}Password reset for '{yxqbot1_BAD.BOLD}{row['display_name']}{yxqbot1_BAD.RESET}{yxqbot1_BAD.GREEN}'. "
        f"They will need to log in with the new password.{yxqbot1_BAD.RESET}"
    )


def _execute_player_command(username: str, display_name: str, raw_cmd: str) -> tuple[str, str]:
    with _LOCK:
        conn = _get_hub_conn()
        try:
            with conn:
                conn.execute(
                    "UPDATE users SET last_seen = ?, last_seen_ts = ? WHERE username = ?",
                    (_now_iso(), time.time(), username),
                )

            stripped = raw_cmd.strip()
            q = stripped.lower()
            meta = _SESSION_META.setdefault(
                username, {"last_hunt_time": -10.0, "admin": False, "semi_admin": False}
            )

            # Intercept server-level admin account commands (preserves 'admin <password>' login)
            admin_body = None
            if q.startswith("yxq admin "):
                admin_body = stripped[10:].strip()
            elif q == "yxq admin":
                admin_body = "help"
            elif q.startswith("admin "):
                candidate = stripped[6:].strip()
                sub = candidate.split(maxsplit=1)[0].lower()
                has_extra = len(candidate.split(maxsplit=1)) > 1
                if sub in ("delete", "del", "rename", "resetpw") and (meta.get("admin") or has_extra):
                    admin_body = candidate
                elif sub in ("users", "list", "help") and meta.get("admin"):
                    admin_body = candidate

            if admin_body is not None:
                if not meta.get("admin"):
                    return (
                        f"{yxqbot1_BAD.RED}Admin mode required. Enable it first with: admin <password>{yxqbot1_BAD.RESET}",
                        display_name,
                    )
                sub_parts = admin_body.split(maxsplit=1)
                sub = sub_parts[0].lower()
                sub_arg = sub_parts[1] if len(sub_parts) > 1 else ""

                if sub == "help":
                    return _admin_help(), display_name
                if sub in ("users", "list"):
                    return _admin_list_users(conn), display_name
                if sub in ("delete", "del"):
                    msg, _ = _admin_delete_account(conn, sub_arg)
                    return msg, display_name
                if sub == "rename":
                    msg, _new_key, new_disp = _admin_rename_account(conn, sub_arg, username)
                    return msg, (new_disp if new_disp else display_name)
                if sub == "resetpw":
                    return _admin_reset_password(conn, sub_arg), display_name
                return f"Unknown admin subcommand '{sub}'. Type 'admin help' to view commands.", display_name

            lb_arg = yxqbot1_BAD._extract_prefix_arg(
                q, ("yxq leaderboard", "yxqleaderboard", "yxq lb", "yxqlb", "leaderboard", "lb")
            )
            if lb_arg is not None:
                return _render_leaderboard(conn, lb_arg, username), display_name

            insp_arg = yxqbot1_BAD._extract_prefix_arg(
                q, ("yxq inspect", "yxqinspect", "inspect", "yxq lookup", "lookup")
            )
            if insp_arg is not None:
                return _render_inspect(conn, insp_arg), display_name

            who_arg = yxqbot1_BAD._extract_prefix_arg(q, ("yxq who", "yxqwho", "who"))
            if who_arg is not None:
                return (_render_inspect(conn, who_arg) if who_arg.strip() else _render_players(conn)), display_name

            if q in ("yxq players", "yxqplayers", "players", "yxq online", "online"):
                return _render_players(conn), display_name

            pvp_arg = yxqbot1_BAD._extract_prefix_arg(
                q, ("yxq pvp", "yxqpvp", "pvp", "yxq duel", "yxqduel", "duel")
            )
            if pvp_arg is not None:
                return _run_pvp_battle(conn, username, display_name, pvp_arg), display_name

            # Also allow 'yxq battle <username>' / 'b <username>' for PvP when arg is not a number
            battle_arg = yxqbot1_BAD._extract_prefix_arg(q, ("yxq battle", "yxqbattle", "yxqb", "b"))
            if battle_arg is not None and battle_arg.strip() and not battle_arg.strip().isdigit():
                return _run_pvp_battle(conn, username, display_name, battle_arg), display_name

            prof_arg = yxqbot1_BAD._extract_prefix_arg(q, ("yxq profile", "yxqprofile", "profile"))
            if prof_arg is not None and not prof_arg.strip().startswith("wipe"):
                return (
                    "In multiplayer, your account is tied to your login. Use 'yxq inspect <user>' or 'yxq profile wipe confirm'.",
                    display_name,
                )
            if yxqbot1_BAD._extract_prefix_arg(q, ("yxq backup", "yxqbackup", "backup")) is not None:
                return "Server backups are managed automatically by the host.", display_name

            user_db = _user_db_path(conn, username)
            yxqbot1_BAD.close_db()
            yxqbot1_BAD._reset_state()
            yxqbot1_BAD.DB_FILE = str(user_db)
            yxqbot1_BAD._current_profile = display_name
            yxqbot1_BAD.init_db()
            yxqbot1_BAD.load_game()

            global_raid_before = _load_global_raid(conn)
            yxqbot1_BAD.raid_state = dict(global_raid_before)

            yxqbot1_BAD.last_hunt_time = meta["last_hunt_time"]
            yxqbot1_BAD.admin = meta["admin"]
            yxqbot1_BAD.semi_admin = meta["semi_admin"]
            yxqbot1_BAD._bj_game = meta.get("bj_game")

            buf = io.StringIO()
            with redirect_stdout(buf):
                yxqbot1_BAD.commands(raw_cmd)
                if q in ("yxq help", "yxqhelp", "help", "yxq ?", "yxq?", "?"):
                    mp_lines = [
                        "  yxq leaderboard (lb) [category] : View Top 15 global rankings (incl. pvp)",
                        "  yxq pvp <username>              : Battle another online player (or 'yxq battle <user>')",
                        "  yxq inspect <username>          : Inspect another player's stats",
                        "  yxq players                     : List registered players & online status",
                        "  yxq raid [fight] [count]        : Battle the SHARED Global Raid Boss!",
                        "  yxq profile wipe confirm        : Reset your own account to a fresh start",
                    ]
                    if yxqbot1_BAD.admin:
                        mp_lines.append("  admin help                      : View server admin account commands")
                    yxqbot1_BAD.frame("Multiplayer Commands", mp_lines)

            meta["last_hunt_time"] = yxqbot1_BAD.last_hunt_time
            meta["admin"] = yxqbot1_BAD.admin
            meta["semi_admin"] = yxqbot1_BAD.semi_admin
            meta["bj_game"] = yxqbot1_BAD._bj_game

            if yxqbot1_BAD.raid_state != global_raid_before:
                killed = yxqbot1_BAD.raid_state["tier"] > global_raid_before["tier"]
                _save_global_raid(conn, yxqbot1_BAD.raid_state, killer_name=display_name if killed else None)

            yxqbot1_BAD.save_game()
            _sync_user_leaderboard(conn, username, display_name)
            yxqbot1_BAD.close_db()

            out = buf.getvalue().rstrip("\n")
            return (out if out else "(OK)"), display_name
        finally:
            conn.close()


@app.get("/health")
def health():
    return jsonify({"ok": True, "status": "online", "version": yxqbot1_BAD.BOT_VERSION})


@app.post("/register")
def register():
    data = request.get_json(silent=True) or {}
    raw_user = str(data.get("username", "")).strip()
    password = str(data.get("password", ""))

    if not _USERNAME_RE.match(raw_user):
        return jsonify({"ok": False, "error": "Username must be 3-20 chars (letters, numbers, _, -)."}), 400
    if len(password) < 8:
        return jsonify({"ok": False, "error": "Password must be at least 8 characters."}), 400

    username = raw_user.lower()
    db_filename = _make_db_filename(username)
    with _LOCK:
        conn = _get_hub_conn()
        try:
            exists = conn.execute("SELECT 1 FROM users WHERE username = ?", (username,)).fetchone()
            if exists:
                return jsonify({"ok": False, "error": f"Username '{raw_user}' is already taken."}), 409

            salt, pw_hash = _hash_password(password)
            token = secrets.token_urlsafe(32)
            now_str = _now_iso()
            with conn:
                conn.execute(
                    "INSERT INTO users (username, display_name, pw_salt, pw_hash, token, created_at, last_seen, last_seen_ts, db_file) "
                    "VALUES (?, ?, ?, ?, ?, ?, ?, ?, ?)",
                    (username, raw_user, salt, pw_hash, token, now_str, now_str, time.time(), db_filename),
                )

            yxqbot1_BAD.close_db()
            yxqbot1_BAD._reset_state()
            yxqbot1_BAD.DB_FILE = str(USERS_DIR / db_filename)
            yxqbot1_BAD._current_profile = raw_user
            yxqbot1_BAD.init_db()
            yxqbot1_BAD.load_game()
            yxqbot1_BAD.save_game()
            _sync_user_leaderboard(conn, username, raw_user)
            yxqbot1_BAD.close_db()

            return jsonify({"ok": True, "username": raw_user, "token": token})
        finally:
            conn.close()


@app.post("/login")
def login():
    data = request.get_json(silent=True) or {}
    raw_user = str(data.get("username", "")).strip()
    password = str(data.get("password", ""))
    username = raw_user.lower()

    with _LOCK:
        conn = _get_hub_conn()
        try:
            row = conn.execute(
                "SELECT username, display_name, pw_salt, pw_hash FROM users WHERE username = ?",
                (username,),
            ).fetchone()
            if not row:
                return jsonify({"ok": False, "error": "Invalid username or password."}), 401

            _, candidate = _hash_password(password, bytes(row["pw_salt"]))
            if not hmac.compare_digest(candidate, bytes(row["pw_hash"])):
                return jsonify({"ok": False, "error": "Invalid username or password."}), 401

            token = secrets.token_urlsafe(32)
            with conn:
                conn.execute(
                    "UPDATE users SET token = ?, last_seen = ?, last_seen_ts = ? WHERE username = ?",
                    (token, _now_iso(), time.time(), username),
                )
            return jsonify({"ok": True, "username": row["display_name"], "token": token})
        finally:
            conn.close()


@app.post("/command")
def command():
    data = request.get_json(silent=True) or {}
    token = str(data.get("token", "")).strip()
    cmd = str(data.get("command", "")).strip()

    if not token:
        return jsonify({"ok": False, "error": "Not authenticated. Please log in."}), 401
    if not cmd:
        return jsonify({"ok": True, "output": ""})
    if len(cmd) > 4096:
        return jsonify({"ok": False, "error": "Command too long."}), 400

    with _LOCK:
        conn = _get_hub_conn()
        try:
            row = conn.execute(
                "SELECT username, display_name FROM users WHERE token = ?",
                (token,),
            ).fetchone()
        finally:
            conn.close()

    if not row:
        return jsonify({"ok": False, "error": "Session expired. Please log in again."}), 401

    output, updated_display_name = _execute_player_command(row["username"], row["display_name"], cmd)
    return jsonify({"ok": True, "output": output, "username": updated_display_name})


_init_hub_db()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", "5000"))
    print(f"YxqBot {yxqbot1_BAD.BOT_VERSION} Multiplayer Server listening on http://0.0.0.0:{port}")
    app.run(host="0.0.0.0", port=port, threaded=True)