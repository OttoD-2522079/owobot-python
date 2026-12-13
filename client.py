from __future__ import annotations

import getpass
import json
import os
from pathlib import Path
import ssl
import sys
import urllib.error
import urllib.request

# Enable ANSI escape colors on Windows terminals
if os.name == "nt":
    os.system("")

try:
    import certifi
    _SSL_CONTEXT = ssl.create_default_context(cafile=certifi.where())
except ImportError:
    _SSL_CONTEXT = ssl.create_default_context()

RESET = "\033[0m"
BOLD = "\033[1m"
GREEN = "\033[38;5;82m"
YELLOW = "\033[38;5;220m"
RED = "\033[38;5;196m"
CYAN = "\033[38;5;51m"

DEFAULT_SERVER_URL = os.environ.get("YXQ_SERVER_URL", "http://74.152.67.41:5000")
SESSION_FILE = Path.home() / ".yxqbot_session.json"


def _load_session() -> dict:
    if SESSION_FILE.exists():
        try:
            return json.loads(SESSION_FILE.read_text(encoding="utf-8"))
        except Exception:
            pass
    return {"server_url": DEFAULT_SERVER_URL, "username": "", "token": ""}


def _save_session(session: dict) -> None:
    SESSION_FILE.parent.mkdir(parents=True, exist_ok=True)
    SESSION_FILE.write_text(json.dumps(session, indent=2), encoding="utf-8")


def _api_post(server_url: str, path: str, payload: dict) -> dict:
    url = server_url.rstrip("/") + path
    body = json.dumps(payload).encode("utf-8")
    req = urllib.request.Request(
        url,
        data=body,
        headers={
            "Content-Type": "application/json",
            "User-Agent": "YxqBotClient/8.0",
        },
        method="POST",
    )
    for attempt in range(2):
        try:
            with urllib.request.urlopen(req, timeout=45, context=_SSL_CONTEXT) as resp:
                return json.loads(resp.read().decode("utf-8"))
        except urllib.error.HTTPError as e:
            try:
                err_body = json.loads(e.read().decode("utf-8"))
                return {"ok": False, "error": err_body.get("error", f"HTTP {e.code}")}
            except Exception:
                return {"ok": False, "error": f"Server returned HTTP {e.code}"}
        except TimeoutError:
            if attempt == 0:
                continue
            return {"ok": False, "error": "Server timed out. Try your command again!"}
        except urllib.error.URLError as e:
            if isinstance(e.reason, TimeoutError) and attempt == 0:
                continue
            return {"ok": False, "error": f"Could not reach server ({e.reason}). Check your server URL!"}
    return {"ok": False, "error": "Request failed after retry."}


def _authenticate(session: dict) -> dict:
    server_url = session.get("server_url") or DEFAULT_SERVER_URL
    print(f"{CYAN}{BOLD}=== YxqBot Multiplayer Client ==={RESET}")
    print(f"Server: {YELLOW}{server_url}{RESET}")
    print("Commands here: [L]ogin | [R]egister | [S]erver URL")

    while True:
        choice = input("Choose (l/r/s): ").strip().lower()
        if choice in ("s", "server"):
            new_url = input("Enter server URL: ").strip().rstrip("/")
            if new_url:
                if not new_url.startswith(("http://", "https://")):
                    new_url = "https://" + new_url
                server_url = new_url
                session["server_url"] = server_url
                _save_session(session)
                print(f"Server URL set to {YELLOW}{server_url}{RESET}")
            continue

        if choice not in ("l", "login", "r", "register"):
            print("Type 'l' to log in, 'r' to create a new account, or 's' to change server URL.")
            continue

        is_register = choice in ("r", "register")
        prompt = "Username (3-20 chars): " if is_register else "Username: "
        username = input(prompt).strip()
        password = getpass.getpass("Password: ") if sys.stdin.isatty() else input("Password: ")
        endpoint = "/register" if is_register else "/login"
        res = _api_post(server_url, endpoint, {"username": username, "password": password})
        if res.get("ok"):
            session["server_url"] = server_url
            session["username"] = res["username"]
            session["token"] = res["token"]
            _save_session(session)
            print(f"{GREEN}Logged in as {BOLD}{res['username']}{RESET}!")
            return session

        print(f"{RED}{res.get('error', 'Authentication failed.')}{RESET}")


def main() -> None:
    session = _load_session()
    if len(sys.argv) > 1:
        arg_url = sys.argv[1].strip().rstrip("/")
        if not arg_url.startswith(("http://", "https://")):
            arg_url = "https://" + arg_url
        if session.get("server_url") != arg_url:
            session["token"] = ""
            session["username"] = ""
        session["server_url"] = arg_url
        _save_session(session)

    if not session.get("token"):
        session = _authenticate(session)
    else:
        print(
            f"{CYAN}{BOLD}=== YxqBot Multiplayer ==={RESET} "
            f"Connected as {GREEN}{session['username']}{RESET} @ {session['server_url']}"
        )

    print("Type 'yxq help' to see commands, 'yxq lb' for leaderboards, 'logout' to switch account, or 'exit' to quit.")

    while True:
        try:
            cmd = input(f"{CYAN}{session['username']}{RESET} ➢ ").strip()
        except (KeyboardInterrupt, EOFError):
            print("\nGoodbye!")
            break

        if not cmd:
            continue
        low = cmd.lower()
        if low == "exit":
            print("Goodbye!")
            break
        if low == "logout":
            session["token"] = ""
            session["username"] = ""
            _save_session(session)
            session = _authenticate(session)
            continue

        res = _api_post(session["server_url"], "/command", {"token": session["token"], "command": cmd})
        if not res.get("ok"):
            err = res.get("error", "Unknown error")
            print(f"{RED}{err}{RESET}")
            if "expired" in err.lower() or "authenticated" in err.lower():
                session["token"] = ""
                _save_session(session)
                session = _authenticate(session)
            continue

        updated_user = res.get("username")
        if updated_user and updated_user != session.get("username"):
            session["username"] = updated_user
            _save_session(session)

        output = res.get("output", "")
        if output:
            print(output)


if __name__ == "__main__":
    main()