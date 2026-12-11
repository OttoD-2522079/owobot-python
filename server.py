from __future__ import annotations

from contextlib import redirect_stdout
from datetime import datetime, timezone
import hashlib
import hmac
import io
import json
import os
from pathlib import Path
import re
import secrets
import sqlite3
import threading
import time

from flask import Flask, jsonify, request

import owobot

owobot.SERVER_MODE = True

app = Flask(__name__)

DATA_DIR = Path(os.environ.get("OWO_DATA_DIR", "server_data"))
USERS_DIR = DATA_DIR / "users"
HUB_DB_PATH = DATA_DIR / "global_hub.db"

ONLINE_WINDOW_SECS = 300  # 5 minutes

_USERNAME_RE = re.compile(r"^[a-zA-Z0-9_-]{3,20}$")
_LOCK = threading.RLock()
_SESSION_META: dict[str, dict] = {}


def _now_iso() -> str:
    return datetime.now(timezone.utc).strftime("%Y-%m-%d %H:%M UTC")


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
                    last_seen_ts REAL NOT NULL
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
            # Safe schema upgrade for existing databases
            existing_cols = {
                r["name"] for r in conn.execute("PRAGMA table_info(leaderboard)").fetchall()
            }
            if "pvp_wins" not in existing_cols:
                conn.execute("ALTER TABLE leaderboard ADD COLUMN pvp_wins INTEGER NOT NULL DEFAULT 0")
            if "pvp_losses" not in existing_cols:
                conn.execute("ALTER TABLE leaderboard ADD COLUMN pvp_losses INTEGER NOT NULL DEFAULT 0")

            row = conn.execute("SELECT id FROM global_raid WHERE id = 1").fetchone()
            if not row:
                initial = owobot._spawn_raid_boss(1)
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
    zp = owobot._calc_total_zoo_points()
    discovered = sum(1 for a in owobot.all_animals if owobot.lifetime_caught.get(a, 0) > 0)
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
                int(owobot.coins),
                int(zp),
                int(discovered),
                int(owobot.wins),
                int(owobot.losses),
                int(owobot.hunts),
                int(owobot.max_streak),
                int(owobot.tower_best),
                int(owobot.ascensions),
                len(owobot.awakened),
                int(owobot.raids_defeated),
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
        f"Category: {owobot.YELLOW}{label}{owobot.RESET}  |  Switch: 'owo lb <zoo|coins|wins|pvp|streak|tower|ascend|raids>'",
        f"{owobot.grey}{'─' * 70}{owobot.RESET}",
    ]
    if not rows:
        lines.append("No players ranked yet!")
    else:
        for rank, r in enumerate(rows, 1):
            medal = (
                f"{owobot.GOLD}#1 {owobot.RESET}" if rank == 1
                else (f"{owobot.CYAN}#2 {owobot.RESET}" if rank == 2
                else (f"{owobot.YELLOW}#3 {owobot.RESET}" if rank == 3 else f"#{rank:<2}"))
            )
            you_tag = f" {owobot.GREEN}(YOU){owobot.RESET}" if r["username"] == current_user else ""
            lines.append(
                f"{medal} {r['display_name']:<18} : {owobot.BOLD}{r['val']:>15,}{owobot.RESET} {label}{you_tag}"
            )

    all_ranked = conn.execute(
        f"SELECT username, {col} AS val FROM leaderboard ORDER BY {col} DESC, zoo_points DESC"
    ).fetchall()
    for idx, r in enumerate(all_ranked, 1):
        if r["username"] == current_user and idx > 15:
            lines.append(f"{owobot.grey}{'─' * 70}{owobot.RESET}")
            lines.append(f"Your Rank: #{idx} ({r['val']:,} {label})")
            break

    return owobot.render_frame(f"Global Leaderboard — {label}", lines)


def _render_inspect(conn: sqlite3.Connection, target_raw: str) -> str:
    target = target_raw.strip().lower()
    if not target:
        return "Usage: 'owo inspect <username>' (or 'owo who <username>')"

    row = conn.execute(
        "SELECT l.*, u.last_seen, u.last_seen_ts FROM leaderboard l "
        "JOIN users u ON u.username = l.username WHERE l.username = ?",
        (target,),
    ).fetchone()
    if not row:
        return f"Player '{target_raw.strip()}' not found. Use 'owo players' to see registered players."

    online = (time.time() - row["last_seen_ts"]) < ONLINE_WINDOW_SECS
    status = f"{owobot.GREEN}● ONLINE{owobot.RESET}" if online else f"{owobot.grey}○ Last seen {row['last_seen']}{owobot.RESET}"
    wlr = row["wins"] if row["losses"] == 0 else round(row["wins"] / row["losses"], 2)
    pvp_w, pvp_l = row["pvp_wins"], row["pvp_losses"]

    lines = [
        f"Player:         {owobot.BOLD}{row['display_name']}{owobot.RESET}  ({status})",
        f"Zoo Points:     {owobot.CYAN}{row['zoo_points']:,}{owobot.RESET}  |  Discovered: {row['discovered']}/{len(owobot.all_animals)}",
        f"Coins:          {owobot.YELLOW}{row['coins']:,}{owobot.RESET}",
        f"PvE Battles:    {row['wins']:,}W / {row['losses']:,}L (W/L: {wlr})  |  Max Streak: {row['max_streak']}",
        f"PvP Record:     {pvp_w:,}W / {pvp_l:,}L",
        f"Hunts:          {row['hunts']:,}  |  Awakened Species: {row['awakened_count']}",
        f"Abyss Tower:    Best Floor {row['tower_best']:,}  |  Ascensions: {row['ascensions']:,}  |  Raids Slain: {row['raids_defeated']:,}",
    ]
    return owobot.render_frame(f"Player Profile — {row['display_name']}", lines)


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
        f"{owobot.grey}{'─' * 72}{owobot.RESET}",
    ]
    for r in rows:
        is_on = (now_ts - r["last_seen_ts"]) < ONLINE_WINDOW_SECS
        dot = f"{owobot.GREEN}● ONLINE {owobot.RESET}" if is_on else f"{owobot.grey}○ Offline{owobot.RESET}"
        lines.append(
            f"{dot} {r['display_name']:<18} | ZP: {r['zoo_points']:>12,} | PvP W: {r['pvp_wins']:>4,} | {r['last_seen']}"
        )
    lines.append(f"{owobot.grey}{'─' * 72}{owobot.RESET}")
    lines.append("Tip: 'owo inspect <user>' to view stats | 'owo pvp <user>' to battle an online player!")
    return owobot.render_frame("Server Players", lines)


def _load_player_for_pvp(username: str, display_name: str) -> tuple[list[list], float, str]:
    """Loads a user's SQLite save and builds their live combat units, crit lab bonus, and battle speed."""
    user_db = USERS_DIR / f"{username}.db"
    owobot.close_db()
    owobot._reset_state()
    owobot.DB_FILE = str(user_db)
    owobot._current_profile = display_name
    owobot.init_db()
    owobot.load_game()

    active = [(idx, animal) for idx, animal in enumerate(owobot.team, 1) if animal is not None]
    units = owobot._build_player_units(active) if active else []
    crit_lab = owobot.research_lab.get("crit_dmg", 0) * 0.05
    speed_mode = owobot.settings.get("battle_speed", "normal")
    owobot.close_db()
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
        f"Your PvP Record: {owobot.GREEN}{pvp_w:,}W{owobot.RESET} / {owobot.RED}{pvp_l:,}L{owobot.RESET}",
        f"Online Opponents ({len(online_opponents)}): "
        + (", ".join(online_opponents) if online_opponents else f"{owobot.grey}None right now{owobot.RESET}"),
        f"{owobot.grey}{'─' * 66}{owobot.RESET}",
        f"{owobot.BOLD}Recent PvP Matches:{owobot.RESET}",
    ]

    history = conn.execute(
        "SELECT challenger, opponent, winner, rounds, played_at FROM pvp_history "
        "WHERE lower(challenger) = ? OR lower(opponent) = ? ORDER BY id DESC LIMIT 5",
        (username, username),
    ).fetchall()
    if not history:
        lines.append(f"  {owobot.grey}No PvP matches played yet.{owobot.RESET}")
    else:
        for h in history:
            lines.append(
                f"  [{h['played_at']}] {h['challenger']} vs {h['opponent']} → "
                f"{owobot.YELLOW}{h['winner']}{owobot.RESET} won ({h['rounds']} rounds)"
            )

    lines.append(f"{owobot.grey}{'─' * 66}{owobot.RESET}")
    lines.append("Usage: 'owo pvp <username>' (or 'owo battle <username>')")
    return owobot.render_frame("Online PvP Arena", lines)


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
        return f"Player '{target_clean}' not found. Use 'owo players' to see who's online."

    if (time.time() - target_row["last_seen_ts"]) >= ONLINE_WINDOW_SECS:
        return (
            f"{target_row['display_name']} is currently offline! "
            f"You can only battle online players (check 'owo players')."
        )

    opp_name = target_row["display_name"]
    pteam, p_crit_lab, speed_mode = _load_player_for_pvp(username, display_name)
    if not pteam:
        return "You need at least one animal on your team to battle! Use 'owotm 1 <animal>'."

    eteam, e_crit_lab, _ = _load_player_for_pvp(target_user, opp_name)
    if not eteam:
        return f"{opp_name} doesn't have any animals on their team yet!"

    is_instant = (speed_mode == "instant")
    banner = f" {owobot.CYAN}{owobot.BOLD}======= PvP BATTLE: {display_name} vs {opp_name} ======={owobot.RESET}"
    header_lines = [
        banner,
        owobot.render_frame(
            f"{display_name}'s team",
            [
                f"Slot {p[0]}: {p[7]}{p[1]:<10}{owobot.RESET} (Lv.{p[2]}) {owobot._hp_bar(p[3], p[4])} {p[3] / 10} HP | {p[5] / 10} STR | Gear: {p[12]}"
                for p in pteam
            ],
        ),
        owobot.render_frame(
            f"{opp_name}'s team",
            [
                f"Slot {e[0]}: {e[7]}{e[1]:<10}{owobot.RESET} (Lv.{e[2]}) {owobot._hp_bar(e[3], e[4])} {e[3] / 10} HP | {e[5] / 10} STR | Gear: {e[12]}"
                for e in eteam
            ],
        ),
    ]

    buf = io.StringIO()
    with redirect_stdout(buf):
        print("\n".join(header_lines))
        player_won, rounds_elapsed, _ = owobot._run_combat(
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
            f"{owobot.GREEN}{owobot.BOLD}VICTORY!{owobot.RESET} You defeated {owobot.BOLD}{opp_name}{owobot.RESET} in {rounds_elapsed} round(s)!"
        )
    else:
        out_lines.append(
            f"{owobot.RED}{owobot.BOLD}DEFEAT!{owobot.RESET} {owobot.BOLD}{opp_name}{owobot.RESET} defeated your team in {rounds_elapsed} round(s)!"
        )
    out_lines.append(f"{owobot.grey}(PvP matches track separately under 'owo lb pvp' and never affect your PvE streak.){owobot.RESET}")
    return "\n".join(out_lines)


def _execute_player_command(username: str, display_name: str, raw_cmd: str) -> str:
    with _LOCK:
        conn = _get_hub_conn()
        try:
            with conn:
                conn.execute(
                    "UPDATE users SET last_seen = ?, last_seen_ts = ? WHERE username = ?",
                    (_now_iso(), time.time(), username),
                )

            q = raw_cmd.strip().lower()

            lb_arg = owobot._extract_prefix_arg(
                q, ("owo leaderboard", "owoleaderboard", "owo lb", "owolb", "leaderboard", "lb")
            )
            if lb_arg is not None:
                return _render_leaderboard(conn, lb_arg, username)

            insp_arg = owobot._extract_prefix_arg(
                q, ("owo inspect", "owoinspect", "inspect", "owo lookup", "lookup")
            )
            if insp_arg is not None:
                return _render_inspect(conn, insp_arg)

            who_arg = owobot._extract_prefix_arg(q, ("owo who", "owowho", "who"))
            if who_arg is not None:
                return _render_inspect(conn, who_arg) if who_arg.strip() else _render_players(conn)

            if q in ("owo players", "owoplayers", "players", "owo online", "online"):
                return _render_players(conn)

            pvp_arg = owobot._extract_prefix_arg(
                q, ("owo pvp", "owopvp", "pvp", "owo duel", "owoduel", "duel")
            )
            if pvp_arg is not None:
                return _run_pvp_battle(conn, username, display_name, pvp_arg)

            # Also allow 'owo battle <username>' / 'b <username>' for PvP when arg is not a number
            battle_arg = owobot._extract_prefix_arg(q, ("owo battle", "owobattle", "owob", "b"))
            if battle_arg is not None and battle_arg.strip() and not battle_arg.strip().isdigit():
                return _run_pvp_battle(conn, username, display_name, battle_arg)

            prof_arg = owobot._extract_prefix_arg(q, ("owo profile", "owoprofile", "profile"))
            if prof_arg is not None and not prof_arg.strip().startswith("wipe"):
                return "In multiplayer, your account is tied to your login. Use 'owo inspect <user>' or 'owo profile wipe confirm'."
            if owobot._extract_prefix_arg(q, ("owo backup", "owobackup", "backup")) is not None:
                return "Server backups are managed automatically by the host."

            user_db = USERS_DIR / f"{username}.db"
            owobot.close_db()
            owobot._reset_state()
            owobot.DB_FILE = str(user_db)
            owobot._current_profile = display_name
            owobot.init_db()
            owobot.load_game()

            global_raid_before = _load_global_raid(conn)
            owobot.raid_state = dict(global_raid_before)

            meta = _SESSION_META.setdefault(
                username, {"last_hunt_time": -10.0, "admin": False, "semi_admin": False}
            )
            owobot.last_hunt_time = meta["last_hunt_time"]
            owobot.admin = meta["admin"]
            owobot.semi_admin = meta["semi_admin"]
            owobot._bj_game = meta.get("bj_game")

            buf = io.StringIO()
            with redirect_stdout(buf):
                owobot.commands(raw_cmd)
                if q in ("owo help", "owohelp", "help", "owo ?", "owo?", "?"):
                    owobot.frame(
                        "Multiplayer Commands",
                        (
                            "  owo leaderboard (lb) [category] : View Top 15 global rankings (incl. pvp)",
                            "  owo pvp <username>              : Battle another online player (or 'owo battle <user>')",
                            "  owo inspect <username>          : Inspect another player's stats",
                            "  owo players                     : List registered players & online status",
                            "  owo raid [fight] [count]        : Battle the SHARED Global Raid Boss!",
                            "  owo profile wipe confirm        : Reset your own account to a fresh start",
                        ),
                    )

            meta["last_hunt_time"] = owobot.last_hunt_time
            meta["admin"] = owobot.admin
            meta["semi_admin"] = owobot.semi_admin
            meta["bj_game"] = owobot._bj_game

            if owobot.raid_state != global_raid_before:
                killed = owobot.raid_state["tier"] > global_raid_before["tier"]
                _save_global_raid(conn, owobot.raid_state, killer_name=display_name if killed else None)

            owobot.save_game()
            _sync_user_leaderboard(conn, username, display_name)
            owobot.close_db()

            out = buf.getvalue().rstrip("\n")
            return out if out else "(OK)"
        finally:
            conn.close()


@app.get("/health")
def health():
    return jsonify({"ok": True, "status": "online"})


@app.post("/register")
def register():
    data = request.get_json(silent=True) or {}
    raw_user = str(data.get("username", "")).strip()
    password = str(data.get("password", ""))

    if not _USERNAME_RE.match(raw_user):
        return jsonify({"ok": False, "error": "Username must be 3-20 chars (letters, numbers, _, -)."}), 400
    if len(password) < 4:
        return jsonify({"ok": False, "error": "Password must be at least 4 characters."}), 400

    username = raw_user.lower()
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
                    "INSERT INTO users (username, display_name, pw_salt, pw_hash, token, created_at, last_seen, last_seen_ts) "
                    "VALUES (?, ?, ?, ?, ?, ?, ?, ?)",
                    (username, raw_user, salt, pw_hash, token, now_str, now_str, time.time()),
                )

            owobot.close_db()
            owobot._reset_state()
            owobot.DB_FILE = str(USERS_DIR / f"{username}.db")
            owobot._current_profile = raw_user
            owobot.init_db()
            owobot.load_game()
            owobot.save_game()
            _sync_user_leaderboard(conn, username, raw_user)
            owobot.close_db()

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
    if len(cmd) > 200:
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

    output = _execute_player_command(row["username"], row["display_name"], cmd)
    return jsonify({"ok": True, "output": output})


_init_hub_db()

if __name__ == "__main__":
    port = int(os.environ.get("PORT", "5000"))
    print(f"OwoBot Multiplayer Server listening on http://0.0.0.0:{port}")
    app.run(host="0.0.0.0", port=port, threaded=True)
