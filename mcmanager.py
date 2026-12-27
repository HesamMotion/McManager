#!/usr/bin/env python3
"""
MCManager - a modern, easy-to-use Minecraft server launcher & manager.

  * Automatic installer: Vanilla, Paper, Purpur, Fabric or NeoForge.
  * Start / stop / restart, live console, send commands.
  * Performance monitor: CPU, memory, TPS (Paper/Purpur) and history charts.
  * Browse Modrinth: search mods or plugins that match your Minecraft version
    and loader, and install them with one click (required dependencies too).
  * Mods & plugins: enable, disable, delete, upload a .jar, or add from a link.
  * Import Modrinth .mrpack files for Fabric and NeoForge servers.
  * Players: operators, whitelist, bans, kicks, and who is online right now.
  * Online / offline mode switch, server description and server logo.

Uses only the Python 3 standard library. Optional extras:
  pip install psutil   -> CPU and memory graphs
  pip install Pillow   -> automatically resize logos to 64x64

Requires Java: 17+ for most versions, 21+ for 1.20.5 to 1.21.x, 25 for newer.
Run:   python3 mcmanager.py      (opens http://127.0.0.1:8765 in your browser)
"""
import hashlib
import io
import json
import os
import re
import shutil
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.request
import uuid as uuidlib
import webbrowser
import zipfile
from collections import deque
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path
from urllib.parse import parse_qs, unquote, urlencode, urlparse

try:
    import psutil
except ImportError:
    psutil = None

try:
    import webview  # pywebview: native window using Microsoft Edge WebView2 on Windows
except ImportError:
    webview = None

HOST, PORT = "127.0.0.1", 8765
BASE = Path.home() / "MCManager"
BASE.mkdir(parents=True, exist_ok=True)
REGISTRY = BASE / "servers.json"

# Folder that holds MCManager.exe (or this script). Packs and an optional bundled
# Java runtime are looked for here, so they can ship next to the app.
APP_DIR = Path(sys.executable).resolve().parent if getattr(sys, "frozen", False) else Path(__file__).resolve().parent
PACK_DIRS = [APP_DIR / "packs", BASE / "packs"]
PACK_FORMAT = 1

LOCK = threading.Lock()
RUN = {}    # server id -> runtime state (process, logs, samples, ...)
JOBS = {}   # install job id -> progress info
_VCACHE = {}

KINDS = {"vanilla", "paper", "purpur", "fabric", "neoforge"}
LOADER_NAMES = {"vanilla": "Vanilla", "paper": "Paper", "purpur": "Purpur",
                "fabric": "Fabric", "neoforge": "NeoForge"}
SID = r"[A-Za-z0-9]+"
NAME_RE = re.compile(r"^[A-Za-z0-9_.]{1,16}$")
MOJANG_MANIFEST = "https://piston-meta.mojang.com/mc/game/version_manifest_v2.json"
NEOFORGE_META = "https://maven.neoforged.net/releases/net/neoforged/neoforge/maven-metadata.xml"
MR_API = "https://api.modrinth.com/v2"
MR_LOADERS = {
    "paper": ["paper", "purpur", "spigot", "bukkit"],
    "purpur": ["paper", "purpur", "spigot", "bukkit"],
    "fabric": ["fabric"],
    "neoforge": ["neoforge"],
}
ICON_NAME = "server-icon.png"
TPS_RE = re.compile(r"TPS from last 1m, 5m, 15m:\s*\*?([\d.]+),?\s*\*?([\d.]+),?\s*\*?([\d.]+)")
PROP_KEYS = ["motd", "max-players", "difficulty", "gamemode", "pvp", "white-list",
             "online-mode", "view-distance", "allow-flight", "server-port"]
PLAYER_CMDS = {
    "op": "op {n}",
    "deop": "deop {n}",
    "whitelist_add": "whitelist add {n}",
    "whitelist_remove": "whitelist remove {n}",
    "ban": "ban {n} Banned from MCManager",
    "pardon": "pardon {n}",
    "kick": "kick {n} Kicked by an operator",
}
UA = {"User-Agent": "MCManager/1.1 (local server manager)"}
JAVA_BIN = "java.exe" if sys.platform == "win32" else "java"
# Stop Windows from popping up a black console window for every java process.
NO_WINDOW = subprocess.CREATE_NO_WINDOW if sys.platform == "win32" else 0


# ----------------------------------------------------------------------------
# Small helpers
# ----------------------------------------------------------------------------
def http_json(url):
    req = urllib.request.Request(url, headers=UA)
    try:
        with urllib.request.urlopen(req, timeout=30) as r:
            return json.loads(r.read().decode("utf-8"))
    except urllib.error.HTTPError as e:
        raise RuntimeError(f"HTTP {e.code} ({e.reason}) from {url}")
    except urllib.error.URLError as e:
        raise RuntimeError(f"No connection to {url} ({e.reason})")


def download(url, dest, progress=None):
    req = urllib.request.Request(url, headers=UA)
    tmp = Path(str(dest) + ".part")
    with urllib.request.urlopen(req, timeout=120) as r, open(tmp, "wb") as f:
        total = int(r.headers.get("Content-Length") or 0)
        done = 0
        while True:
            chunk = r.read(65536)
            if not chunk:
                break
            f.write(chunk)
            done += len(chunk)
            if progress and total:
                progress(done / total)
    tmp.replace(dest)


def read_json(path, default):
    try:
        return json.loads(Path(path).read_text(encoding="utf-8"))
    except Exception:
        return default


def write_json(path, data):
    Path(path).write_text(json.dumps(data, indent=2), encoding="utf-8")


def load_registry():
    return read_json(REGISTRY, [])


def save_registry(items):
    write_json(REGISTRY, items)


def get_server(sid):
    for s in load_registry():
        if s["id"] == sid:
            return s
    raise KeyError("Server not found")


def server_dir(s):
    return BASE / "servers" / s["id"]


def read_props(d):
    out = {}
    p = d / "server.properties"
    if p.exists():
        for line in p.read_text(encoding="utf-8", errors="replace").splitlines():
            if "=" in line and not line.startswith("#"):
                k, v = line.split("=", 1)
                out[k.strip()] = v.strip()
    return out


def write_props(d, updates):
    p = d / "server.properties"
    lines = p.read_text(encoding="utf-8", errors="replace").splitlines() if p.exists() else []
    seen, new = set(), []
    for line in lines:
        if "=" in line and not line.startswith("#"):
            k = line.split("=", 1)[0].strip()
            if k in updates:
                new.append(f"{k}={updates[k]}")
                seen.add(k)
                continue
        new.append(line)
    for k, v in updates.items():
        if k not in seen:
            new.append(f"{k}={v}")
    p.write_text("\n".join(new) + "\n", encoding="utf-8")


def safe_name(n):
    n = Path(n).name
    if n.startswith(".") or not (n.endswith(".jar") or n.endswith(".jar.disabled")):
        raise ValueError("Only .jar files are allowed")
    return n


def java_candidates():
    """Every Java install we can find: JAVA_HOME, common Windows JDK folders, then PATH."""
    paths = [APP_DIR / "runtime" / "bin" / JAVA_BIN]  # bundled runtime, if shipped
    home = os.environ.get("JAVA_HOME")
    if home:
        paths.append(Path(home) / "bin" / JAVA_BIN)
    if sys.platform == "win32":
        for env in ("ProgramFiles", "ProgramFiles(x86)"):
            base = os.environ.get(env)
            if not base:
                continue
            for pattern in ("Eclipse Adoptium/jdk-*", "Java/jdk-*", "Java/jre-*",
                            "Microsoft/jdk-*", "Zulu/zulu-*"):
                for folder in sorted(Path(base).glob(pattern), reverse=True):
                    paths.append(folder / "bin" / JAVA_BIN)
    on_path = shutil.which("java")
    if on_path:
        paths.append(Path(on_path))
    out, seen = [], set()
    for p in paths:
        key = str(p).lower()
        if p.exists() and key not in seen:
            seen.add(key)
            out.append(p)
    return out


def java_version_of(path):
    try:
        r = subprocess.run([str(path), "-version"], capture_output=True, text=True,
                           timeout=15, creationflags=NO_WINDOW)
    except (OSError, subprocess.TimeoutExpired):
        return None
    m = re.search(r'version "(\d+)(?:\.(\d+))?', r.stderr + r.stdout)
    if not m:
        return None
    a, b = int(m.group(1)), m.group(2)
    return int(b) if a == 1 and b else a


def pick_java(need=None):
    """Return (path, version) of the best Java: the oldest that meets `need`, else the newest."""
    found = []
    for p in java_candidates():
        v = java_version_of(p)
        if v:
            found.append((v, p))
    if not found:
        return None, None
    if need:
        ok = sorted((f for f in found if f[0] >= need), key=lambda f: f[0])
        if ok:
            v, p = ok[0]
            return p, v
    v, p = max(found, key=lambda f: f[0])
    return p, v


def java_major():
    _, v = pick_java()
    return v


def java_for(s):
    path, _ = pick_java(required_java(s["version"]))
    return str(path) if path else "java"


def required_java(mc):
    nums = [int(x) for x in re.findall(r"\d+", mc)] + [0, 0]
    if nums[0] >= 26:  # newer Minecraft version scheme (26.1, 26.2, ...)
        return 25
    if nums[0] != 1:
        return 21
    minor, patch = nums[1], nums[2]
    if minor >= 21 or (minor == 20 and patch >= 5):
        return 21
    if minor >= 18 or minor == 17:
        return 17
    return 8


def fmt_dur(sec):
    h, rem = divmod(int(sec), 3600)
    m, s = divmod(rem, 60)
    return f"{h}h {m:02d}m" if h else f"{m}m {s:02d}s"


# ----------------------------------------------------------------------------
# Version lists
# ----------------------------------------------------------------------------
def neoforge_raw():
    """All NeoForge build numbers (e.g. 21.1.65), newest first."""
    cached = _VCACHE.get("neoforge-raw")
    if cached and time.time() - cached[0] < 3600:
        return cached[1]
    req = urllib.request.Request(NEOFORGE_META, headers=UA)
    with urllib.request.urlopen(req, timeout=30) as r:
        xml = r.read().decode("utf-8")
    vs = list(reversed(re.findall(r"<version>([^<]+)</version>", xml)))
    _VCACHE["neoforge-raw"] = (time.time(), vs)
    return vs


def neoforge_mc(build):
    """Map a NeoForge build (21.1.65) to its Minecraft version (1.21.1)."""
    p = build.split(".")
    return "1." + p[0] + ("" if p[1] == "0" else "." + p[1])


def neoforge_versions():
    out = []
    for v in neoforge_raw():
        if "-" in v:  # skip beta builds
            continue
        mc = neoforge_mc(v)
        if mc not in out:
            out.append(mc)
    return out


def neoforge_latest(mc):
    for v in neoforge_raw():
        if "-" not in v and neoforge_mc(v) == mc:
            return v
    raise ValueError(f"No NeoForge build exists for Minecraft {mc}")


PAPER_FILL = "https://fill.papermc.io/v3/projects/paper"
PAPER_V2 = "https://api.papermc.io/v2/projects/paper"


def paper_versions():
    """Paper versions from PaperMC's current API, falling back to the older v2 API."""
    try:
        groups = http_json(PAPER_FILL).get("versions", {})
        found = [v for group in groups.values() for v in group] if isinstance(groups, dict) else list(groups)
        if not found:
            raise ValueError("no versions returned")
    except Exception:
        found = http_json(PAPER_V2)["versions"]
    stable = [v for v in found if re.fullmatch(r"\d+\.\d+(\.\d+)?", v)]
    return sorted(set(stable), key=lambda v: [int(x) for x in v.split(".")], reverse=True)


def paper_download_url(mc):
    try:
        build = http_json(f"{PAPER_FILL}/versions/{mc}/builds/latest")
        return build["downloads"]["server:default"]["url"]
    except Exception:
        builds = http_json(f"{PAPER_V2}/versions/{mc}/builds")["builds"]
        b = builds[-1]
        fname = b["downloads"]["application"]["name"]
        return f"{PAPER_V2}/versions/{mc}/builds/{b['build']}/downloads/{fname}"


def versions_for(kind):
    cached = _VCACHE.get(kind)
    if cached and time.time() - cached[0] < 3600:
        return cached[1]
    if kind == "vanilla":
        m = http_json(MOJANG_MANIFEST)
        vs = [v["id"] for v in m["versions"] if v["type"] == "release"]
    elif kind == "paper":
        vs = paper_versions()
    elif kind == "purpur":
        vs = list(reversed(http_json("https://api.purpurmc.org/v2/purpur")["versions"]))
    elif kind == "fabric":
        vs = [v["version"] for v in http_json("https://meta.fabricmc.net/v2/versions/game") if v["stable"]]
    elif kind == "neoforge":
        vs = neoforge_versions()
    else:
        raise ValueError("Unknown server type")
    _VCACHE[kind] = (time.time(), vs)
    return vs


# ----------------------------------------------------------------------------
# Installer
# ----------------------------------------------------------------------------
def resolve_server_url(kind, mc, requested_loader=None):
    if kind == "vanilla":
        m = http_json(MOJANG_MANIFEST)
        entry = next((v for v in m["versions"] if v["id"] == mc), None)
        if not entry:
            raise ValueError(f"Minecraft {mc} was not found")
        meta = http_json(entry["url"])
        srv = meta.get("downloads", {}).get("server")
        if not srv:
            raise ValueError("This version has no official server download")
        return srv["url"]
    if kind == "paper":
        return paper_download_url(mc)
    if kind == "purpur":
        return f"https://api.purpurmc.org/v2/purpur/{mc}/latest/download"
    if kind == "fabric":
        loader = requested_loader or http_json(f"https://meta.fabricmc.net/v2/versions/loader/{mc}")[0]["loader"]["version"]
        installer = next(i for i in http_json("https://meta.fabricmc.net/v2/versions/installer")
                         if i["stable"])["version"]
        return f"https://meta.fabricmc.net/v2/versions/loader/{mc}/{loader}/{installer}/server/jar"
    raise ValueError("Unknown server type")


def neoforge_install(job, d, mc, requested_version=None):
    """Run the official NeoForge installer inside the server folder."""
    need = required_java(mc)
    jp, have = pick_java(need)
    if jp is None:
        raise RuntimeError("Java is required to install NeoForge. Install Java, then try again.")
    if have < need:
        raise RuntimeError(f"Minecraft {mc} needs Java {need}+, but you have Java {have}.")
    nf = requested_version or neoforge_latest(mc)
    installer = d / "neoforge-installer.jar"
    url = (f"https://maven.neoforged.net/releases/net/neoforged/neoforge/"
           f"{nf}/neoforge-{nf}-installer.jar")

    def prog(p):
        job["progress"] = 0.05 + 0.6 * p
        job["message"] = f"Downloading NeoForge {nf} installer… {int(p * 100)}%"

    download(url, installer, prog)
    job["progress"] = 0.7
    job["message"] = "Installing NeoForge libraries (this can take a few minutes)…"
    r = subprocess.run([str(jp), "-jar", installer.name, "--installServer"], cwd=d,
                       capture_output=True, text=True, timeout=1800, creationflags=NO_WINDOW)
    installer.unlink(missing_ok=True)
    if r.returncode != 0:
        tail = (r.stdout + r.stderr).strip()[-400:]
        raise RuntimeError(f"The NeoForge installer failed. {tail}")
    return nf


def launch_cmd(d, s, ram):
    """Build the java command. NeoForge uses an args file; the others use server.jar."""
    if s["type"] == "neoforge":
        nf = s.get("loader_version")
        if not nf:
            raise RuntimeError("The NeoForge install is incomplete. Reinstall this server.")
        args = f"libraries/net/neoforged/neoforge/{nf}/" + (
            "win_args.txt" if sys.platform == "win32" else "unix_args.txt")
        if not (d / args).exists():
            raise RuntimeError("NeoForge files are missing. Reinstall this server.")
        cmd = [java_for(s), f"-Xmx{ram}M"]
        if (d / "user_jvm_args.txt").exists():
            cmd.append("@user_jvm_args.txt")
        return cmd + [f"@{args}", "nogui"]
    if not (d / "server.jar").exists():
        raise RuntimeError("The server file is missing. Try reinstalling this server.")
    return [java_for(s), f"-Xmx{ram}M", "-jar", "server.jar", "nogui"]


def install_source(kind, mc, requested_loader=None):
    """Return the download URL and exact loader build when one was requested."""
    if kind == "neoforge":
        nf = requested_loader or neoforge_latest(mc)
        return (f"https://maven.neoforged.net/releases/net/neoforged/neoforge/"
                f"{nf}/neoforge-{nf}-installer.jar", nf)
    return resolve_server_url(kind, mc, requested_loader), requested_loader if kind == "fabric" else None


# Files that belong to one particular server, so they are never copied to another.
CORE_SKIP = {"eula.txt", "server.properties", "ops.json", "whitelist.json",
             "banned-players.json", "banned-ips.json", "usercache.json", "server-icon.png",
             "session.lock", "logs", "crash-reports", "mods", "plugins", "config",
             "mcmanager-modrinth.json", "neoforge-installer.jar"}


def find_template(url):
    """An existing registered server built from the same download source, if one has its files."""
    for s in load_registry():
        if s.get("source_url") != url:
            continue
        sd = server_dir(s)
        if (sd / "server.jar").exists() or (sd / "libraries").exists():
            return s
    return None


def copy_core(src, dst):
    for f in src.iterdir():
        if f.name in CORE_SKIP or f.name.startswith("world") or f.name.endswith(".part"):
            continue
        if f.is_dir():
            shutil.copytree(f, dst / f.name, dirs_exist_ok=True)
        else:
            shutil.copy2(f, dst / f.name)


def first_boot(job, d, cmd):
    """Run the server once so it generates its world and config files."""
    if java_major() is None:
        return False
    job["message"] = "Generating your world (first start, this takes a minute)…"
    proc = subprocess.Popen(
        cmd, cwd=d, creationflags=NO_WINDOW,
        stdin=subprocess.PIPE, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
        text=True, encoding="utf-8", errors="replace")
    t0 = time.time()
    for line in proc.stdout:
        if "Done (" in line:
            proc.stdin.write("stop\n")
            proc.stdin.flush()
            break
        if time.time() - t0 > 900:
            proc.kill()
            break

    def drain():
        for _ in proc.stdout:
            pass

    threading.Thread(target=drain, daemon=True).start()
    try:
        proc.wait(timeout=120)
    except subprocess.TimeoutExpired:
        proc.kill()
    return True


def install(job, cfg):
    sid, kind, mc = job["id"], cfg["type"], cfg["version"]
    d = BASE / "servers" / sid
    try:
        d.mkdir(parents=True, exist_ok=True)
        job["message"] = "Finding the right server file…"
        url, loader_version = install_source(kind, mc, cfg.get("loader_version"))
        template = find_template(url)
        if template:
            # Same build already exists on this PC: copy its server files instead of downloading.
            job["progress"] = 0.7
            job["message"] = f"Reusing server files from \"{template['name']}\" (no download needed)…"
            copy_core(server_dir(template), d)
        elif kind == "neoforge":
            loader_version = neoforge_install(job, d, mc, cfg.get("loader_version"))
        else:
            def prog(p):
                job["progress"] = 0.05 + 0.75 * p
                job["message"] = f"Downloading server file… {int(p * 100)}%"

            download(url, d / "server.jar", prog)

        job["progress"] = 0.82
        job["message"] = "Accepting the EULA and writing settings…"
        (d / "eula.txt").write_text("# Accepted through MCManager\neula=true\n", encoding="utf-8")
        write_props(d, {
            "motd": cfg["name"], "server-port": str(cfg["port"]), "max-players": "20",
            "difficulty": "easy", "gamemode": "survival", "pvp": "true",
            "online-mode": "true", "enforce-secure-profile": "true",
            "white-list": "false", "view-distance": "10", "allow-flight": "false",
        })
        if kind in ("paper", "purpur"):
            (d / "plugins").mkdir(exist_ok=True)
        elif kind in ("fabric", "neoforge"):
            (d / "mods").mkdir(exist_ok=True)

        rec = {"id": sid, "name": cfg["name"], "type": kind, "version": mc,
               "ram": int(cfg["ram"]), "port": int(cfg["port"]),
               "loader_version": loader_version, "description": "",
               "source_url": url}
        with LOCK:
            items = load_registry()
            items.append(rec)
            save_registry(items)

        job["progress"] = 0.88
        if cfg.get("skip_world"):
            ran = False  # pack builder: install only, the world is generated on first start
        else:
            ran = first_boot(job, d, launch_cmd(d, rec, rec["ram"]))
        if ran:
            job.update(status="done", progress=1.0, message="All set! Your server is ready.")
        else:
            job.update(status="done", progress=1.0, message="Installed. Install Java to start it.")
    except Exception as e:
        job.update(status="error", message=str(e))


# ----------------------------------------------------------------------------
# Process control, logs and performance sampling
# ----------------------------------------------------------------------------
def status(sid):
    st = RUN.get(sid)
    if not st or st["proc"].poll() is not None:
        return "stopped"
    return st["state"]


def pump(st):
    proc = st["proc"]
    for raw in proc.stdout:
        line = raw.rstrip("\n")
        st["logs"].append(line)
        if "Done (" in line:
            st["state"] = "running"
        m = TPS_RE.search(line)
        if m:
            st["tps"] = (float(m.group(1)), float(m.group(2)), float(m.group(3)))
        m = re.search(r"\]: (\S+) joined the game", line)
        if m:
            st["online"].add(m.group(1))
        m = re.search(r"\]: (\S+) left the game", line)
        if m:
            st["online"].discard(m.group(1))
    st["logs"].append(f"[MCManager] Server stopped (exit code {proc.wait()}).")


def start_server(sid):
    s = get_server(sid)
    if status(sid) != "stopped":
        raise RuntimeError("The server is already running")
    have = java_major()
    need = required_java(s["version"])
    if have is None:
        raise RuntimeError(f"Java was not found. Install Java {need} or newer to start this server.")
    if have < need:
        raise RuntimeError(f"Minecraft {s['version']} needs Java {need}+, but you have Java {have}.")
    d = server_dir(s)
    cmd = launch_cmd(d, s, s["ram"])
    proc = subprocess.Popen(cmd, cwd=d, creationflags=NO_WINDOW, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                            stderr=subprocess.STDOUT, text=True, bufsize=1,
                            encoding="utf-8", errors="replace")
    st = {"proc": proc, "logs": deque(maxlen=2000), "online": set(), "state": "starting",
          "started": time.time(), "kind": s["type"], "samples": deque(maxlen=180),
          "tps": None, "ps": None, "last_tps": 0.0}
    RUN[sid] = st
    threading.Thread(target=pump, args=(st,), daemon=True).start()


def send(sid, cmd):
    st = RUN.get(sid)
    if not st or st["proc"].poll() is not None:
        raise RuntimeError("The server is not running")
    st["proc"].stdin.write(cmd.replace("\n", " ") + "\n")
    st["proc"].stdin.flush()


def stop_server(sid):
    st = RUN.get(sid)
    if not st or st["proc"].poll() is not None:
        return
    send(sid, "stop")

    def force():
        try:
            st["proc"].wait(timeout=90)
        except subprocess.TimeoutExpired:
            st["proc"].kill()

    threading.Thread(target=force, daemon=True).start()


def wait_stopped(sid, timeout=120):
    end = time.time() + timeout
    while status(sid) != "stopped":
        if time.time() > end:
            raise RuntimeError("The server is taking too long to stop")
        time.sleep(0.5)


def sampler():
    """Every 2 seconds, record CPU and memory of running servers; ask Paper for TPS."""
    ncpu = (psutil.cpu_count() or 1) if psutil else 1
    while True:
        time.sleep(2)
        try:
            for sid, st in list(RUN.items()):
                if st["proc"].poll() is not None:
                    continue
                now = time.time()
                if st["ps"] is None and psutil:
                    try:
                        st["ps"] = psutil.Process(st["proc"].pid)
                        st["ps"].cpu_percent(None)  # prime the counter
                    except Exception:
                        st["ps"] = None
                cpu = ram = None
                if st["ps"] is not None:
                    try:
                        cpu = round(st["ps"].cpu_percent(None) / ncpu, 1)
                        ram = round(st["ps"].memory_info().rss / 1048576)
                    except Exception:
                        pass
                st["samples"].append({"t": int(now), "cpu": cpu, "ram": ram,
                                      "players": len(st["online"])})
                if (st["kind"] in ("paper", "purpur") and st["state"] == "running"
                        and now - st["last_tps"] > 10):
                    st["last_tps"] = now
                    try:
                        send(sid, "tps")
                    except Exception:
                        pass
        except Exception:
            pass


def view(s):
    sid = s["id"]
    st = status(sid)
    online = len(RUN[sid]["online"]) if st != "stopped" and sid in RUN else 0
    icon = server_dir(s) / ICON_NAME
    return {**s,
            "status": st,
            "online": online,
            "dir": str(server_dir(s)),
            "required_java": required_java(s["version"]),
            "description": s.get("description", ""),
            "has_icon": icon.exists(),
            "icon_rev": int(icon.stat().st_mtime) if icon.exists() else 0,
            "online_mode": read_props(server_dir(s)).get("online-mode", "true") != "false"}


# ----------------------------------------------------------------------------
# Players
# ----------------------------------------------------------------------------
def offline_uuid(name):
    b = bytearray(hashlib.md5(("OfflinePlayer:" + name).encode("utf-8")).digest())
    b[6] = (b[6] & 0x0F) | 0x30
    b[8] = (b[8] & 0x3F) | 0x80
    h = b.hex()
    return f"{h[:8]}-{h[8:12]}-{h[12:16]}-{h[16:20]}-{h[20:]}"


def lookup_profile(d, name):
    for c in read_json(d / "usercache.json", []):
        if c.get("name", "").lower() == name.lower() and c.get("uuid"):
            return c["uuid"], c["name"]
    if read_props(d).get("online-mode", "true") == "false":
        return offline_uuid(name), name
    try:
        p = http_json(f"https://api.mojang.com/users/profiles/minecraft/{name}")
    except Exception:
        raise ValueError(f"Couldn't find a Minecraft account named {name}")
    h = p["id"]
    return f"{h[:8]}-{h[8:12]}-{h[12:16]}-{h[16:20]}-{h[20:]}", p["name"]


def player_action(sid, action, name):
    if action not in PLAYER_CMDS:
        raise ValueError("Unknown action")
    if not NAME_RE.match(name):
        raise ValueError("Enter a valid Minecraft player name")
    s = get_server(sid)
    d = server_dir(s)
    running = status(sid) != "stopped"

    if action == "kick":
        if not running:
            raise ValueError("The server must be running to kick a player")
        send(sid, PLAYER_CMDS[action].format(n=name))
        return "Player kicked"

    if running:
        send(sid, PLAYER_CMDS[action].format(n=name))
        return "Done. The server applied this change."

    files = {"op": "ops.json", "deop": "ops.json",
             "whitelist_add": "whitelist.json", "whitelist_remove": "whitelist.json",
             "ban": "banned-players.json", "pardon": "banned-players.json"}
    path = d / files[action]
    items = [i for i in read_json(path, []) if i.get("name", "").lower() != name.lower()]
    if action in ("op", "whitelist_add", "ban"):
        uid, real = lookup_profile(d, name)
        entry = {"uuid": uid, "name": real}
        if action == "op":
            entry.update(level=4, bypassesPlayerLimit=False)
        if action == "ban":
            entry.update(created=time.strftime("%Y-%m-%d %H:%M:%S %z"), source="MCManager",
                         expires="forever", reason="Banned from MCManager")
        items.append(entry)
    write_json(path, items)
    return "Saved. The change applies the next time the server starts."


def players(sid):
    d = server_dir(get_server(sid))
    cache = read_json(d / "usercache.json", [])
    ops = read_json(d / "ops.json", [])
    wl = read_json(d / "whitelist.json", [])
    bans = read_json(d / "banned-players.json", [])
    online = set(RUN[sid]["online"]) if sid in RUN and status(sid) != "stopped" else set()
    people = {}

    def add(name, uid=None):
        p = people.setdefault(name.lower(), {"name": name, "uuid": "", "online": False,
                                             "op": False, "whitelisted": False, "banned": False})
        if uid:
            p["uuid"] = uid
        return p

    for c in cache:
        add(c["name"], c.get("uuid"))
    for o in ops:
        add(o["name"], o.get("uuid"))["op"] = True
    for w in wl:
        add(w["name"], w.get("uuid"))["whitelisted"] = True
    for b in bans:
        add(b["name"], b.get("uuid"))["banned"] = True
    for n in online:
        add(n)["online"] = True
    return sorted(people.values(), key=lambda p: (not p["online"], p["name"].lower()))


# ----------------------------------------------------------------------------
# Mods & plugins (local files)
# ----------------------------------------------------------------------------
def mods_info(s):
    sub = {"paper": "plugins", "purpur": "plugins", "fabric": "mods", "neoforge": "mods"}.get(s["type"])
    if not sub:
        return None, None
    return server_dir(s) / sub, ("Plugins" if sub == "plugins" else "Mods")


# ----------------------------------------------------------------------------
# Modrinth
# ----------------------------------------------------------------------------
def mr_project_type(s):
    return "plugin" if s["type"] in ("paper", "purpur") else "mod"


def mr_facets(s):
    return [
        [f"project_type:{mr_project_type(s)}"],
        [f"versions:{s['version']}"],
        [f"categories:{loader}" for loader in MR_LOADERS[s["type"]]],
    ]


def tracker_path(s):
    return server_dir(s) / "mcmanager-modrinth.json"


def mr_pick_version(s, project):
    """Newest Modrinth version of a project for this server's Minecraft version and loader."""
    q = urlencode({"loaders": json.dumps(MR_LOADERS[s["type"]]),
                   "game_versions": json.dumps([s["version"]])})
    versions = http_json(f"{MR_API}/project/{project}/version?{q}")
    if not versions:
        raise ValueError(f"No version of this mod exists for Minecraft {s['version']} "
                         f"on {LOADER_NAMES[s['type']]}")
    return versions[0]


def modrinth_install(s, project, title):
    folder, _ = mods_info(s)
    folder.mkdir(parents=True, exist_ok=True)
    tpath = tracker_path(s)
    track = read_json(tpath, {})
    installed, seen = [], set()

    def install_one(pid, depth):
        if pid in seen or depth > 8:
            return
        seen.add(pid)
        t = track.get(pid)
        if t and (folder / t["filename"]).exists():
            return
        v = mr_pick_version(s, pid)
        for dep in v.get("dependencies", []):
            if dep.get("dependency_type") == "required" and dep.get("project_id"):
                install_one(dep["project_id"], depth + 1)
        f = next((x for x in v["files"] if x.get("primary")), v["files"][0])
        fname = safe_name(f["filename"])
        download(f["url"], folder / fname)
        track[pid] = {"filename": fname, "title": title if pid == project else pid,
                      "version": v.get("version_number", "")}
        installed.append(fname)

    install_one(project, 0)
    write_json(tpath, track)
    return installed


# ----------------------------------------------------------------------------
# Logo helpers
# ----------------------------------------------------------------------------
def png_size(b):
    if len(b) < 24 or b[:8] != b"\x89PNG\r\n\x1a\n":
        return None
    return struct.unpack(">II", b[16:24])


# ----------------------------------------------------------------------------
# HTTP API
# ----------------------------------------------------------------------------
class Raw:
    """A non-JSON response, such as an image."""
    def __init__(self, data, ctype):
        self.data = data
        self.ctype = ctype


ROUTES = []


def route(method, pattern):
    def deco(fn):
        ROUTES.append((method, re.compile("^" + pattern + "$"), fn))
        return fn
    return deco


@route("GET", r"/api/system")
def _(m, raw, q):
    return {"java": java_major(), "psutil": psutil is not None, "base": str(BASE)}


@route("POST", r"/api/shutdown")
def _(m, raw, q):
    """Stop every running Minecraft server after the UI confirms it is closing."""
    threading.Thread(target=shutdown_all, name="MCManager-shutdown", daemon=True).start()
    return {"ok": True, "message": "Server shutdown started"}


@route("GET", r"/api/versions")
def _(m, raw, q):
    kind = q.get("type", [""])[0]
    if kind not in KINDS:
        raise ValueError("Unknown server type")
    return {"versions": versions_for(kind)}


@route("GET", r"/api/servers")
def _(m, raw, q):
    return [view(s) for s in load_registry()]


@route("POST", r"/api/servers")
def _(m, raw, q):
    cfg = json.loads(raw or b"{}")
    if not cfg.get("eula"):
        raise ValueError("Please accept the Minecraft EULA to continue")
    if cfg.get("type") not in KINDS or not cfg.get("version"):
        raise ValueError("Pick a server type and version")
    cfg["name"] = (cfg.get("name") or "").strip()[:40] or "My Server"
    sid = uuidlib.uuid4().hex[:10]
    job = {"id": sid, "status": "running", "progress": 0.0, "message": "Starting…"}
    JOBS[sid] = job
    threading.Thread(target=install, args=(job, cfg), daemon=True).start()
    return {"id": sid}


@route("GET", rf"/api/jobs/({SID})")
def _(m, raw, q):
    j = JOBS.get(m.group(1))
    if not j:
        raise KeyError("Job not found")
    return j


@route("GET", rf"/api/servers/({SID})")
def _(m, raw, q):
    return view(get_server(m.group(1)))


@route("POST", rf"/api/servers/({SID})/open-folder")
def _(m, raw, q):
    """Open this server's directory in the operating-system file manager."""
    folder = server_dir(get_server(m.group(1))).resolve()
    if not folder.is_dir():
        raise FileNotFoundError("The server folder does not exist yet")

    if sys.platform == "win32":
        os.startfile(str(folder))
    elif sys.platform == "darwin":
        subprocess.Popen(["open", str(folder)])
    else:
        subprocess.Popen(["xdg-open", str(folder)])

    return {"ok": True}


@route("DELETE", rf"/api/servers/({SID})")
def _(m, raw, q):
    sid = m.group(1)
    get_server(sid)
    if status(sid) != "stopped":
        raise ValueError("Stop the server before removing it")
    with LOCK:
        save_registry([s for s in load_registry() if s["id"] != sid])
    return {"ok": True, "note": "Removed from MCManager. Your files were kept."}


@route("POST", rf"/api/servers/({SID})/meta")
def _(m, raw, q):
    sid = m.group(1)
    get_server(sid)
    b = json.loads(raw or b"{}")
    desc = (b.get("description") or "").strip()[:300]
    with LOCK:
        items = load_registry()
        for it in items:
            if it["id"] == sid:
                it["description"] = desc
        save_registry(items)
    return {"ok": True}


@route("POST", rf"/api/servers/({SID})/online")
def _(m, raw, q):
    s = get_server(m.group(1))
    on = bool(json.loads(raw or b"{}").get("enabled"))
    write_props(server_dir(s), {
        "online-mode": "true" if on else "false",
        "enforce-secure-profile": "true" if on else "false",
    })
    note = ("Online mode is on. Restart the server to apply." if on else
            "Offline mode is on. Restart the server to apply. Players' UUIDs change "
            "between modes, so re-add operators and whitelist entries if needed.")
    return {"ok": True, "note": note}


@route("GET", rf"/api/servers/({SID})/icon")
def _(m, raw, q):
    s = get_server(m.group(1))
    p = server_dir(s) / ICON_NAME
    if not p.exists():
        raise KeyError("No logo")
    return Raw(p.read_bytes(), "image/png")


@route("POST", rf"/api/servers/({SID})/icon")
def _(m, raw, q):
    s = get_server(m.group(1))
    if len(raw) > 5 * 1048576:
        raise ValueError("The logo is too large (max 5 MB)")
    size = png_size(raw)
    if size is None:
        raise ValueError("Upload a PNG image")
    if size != (64, 64):
        try:
            from PIL import Image
        except ImportError:
            raise ValueError(f"The logo must be 64×64 pixels (yours is {size[0]}×{size[1]}). "
                             "Resize it, or run: pip install Pillow so MCManager can resize it.")
        img = Image.open(io.BytesIO(raw)).convert("RGBA").resize((64, 64), Image.LANCZOS)
        buf = io.BytesIO()
        img.save(buf, "PNG")
        raw = buf.getvalue()
    server_dir(s).mkdir(parents=True, exist_ok=True)
    (server_dir(s) / ICON_NAME).write_bytes(raw)
    return {"ok": True}


@route("DELETE", rf"/api/servers/({SID})/icon")
def _(m, raw, q):
    s = get_server(m.group(1))
    (server_dir(s) / ICON_NAME).unlink(missing_ok=True)
    return {"ok": True}


@route("POST", rf"/api/servers/({SID})/action")
def _(m, raw, q):
    sid = m.group(1)
    get_server(sid)
    act = json.loads(raw or b"{}").get("action")
    if act == "start":
        start_server(sid)
    elif act == "stop":
        stop_server(sid)
    elif act == "restart":
        stop_server(sid)
        wait_stopped(sid)
        start_server(sid)
    elif act == "kill":
        st = RUN.get(sid)
        if st and st["proc"].poll() is None:
            st["proc"].kill()
    else:
        raise ValueError("Unknown action")
    return view(get_server(sid))


@route("GET", rf"/api/servers/({SID})/logs")
def _(m, raw, q):
    sid = m.group(1)
    get_server(sid)
    st = RUN.get(sid)
    return {"lines": list(st["logs"]) if st else [], "status": status(sid)}


@route("POST", rf"/api/servers/({SID})/command")
def _(m, raw, q):
    cmd = (json.loads(raw or b"{}").get("command") or "").strip()
    if not cmd:
        raise ValueError("Type a command first")
    send(m.group(1), cmd)
    return {"ok": True}


@route("GET", rf"/api/servers/({SID})/perf")
def _(m, raw, q):
    s = get_server(m.group(1))
    sid = s["id"]
    running = status(sid) != "stopped"
    st = RUN.get(sid) if running else None
    return {
        "psutil": psutil is not None,
        "running": running,
        "allocated": s["ram"],
        "uptime": int(time.time() - st["started"]) if st else 0,
        "samples": list(st["samples"]) if st else [],
        "tps": st["tps"] if st else None,
        "tps_supported": s["type"] in ("paper", "purpur"),
        "players": len(st["online"]) if st else 0,
    }


@route("GET", rf"/api/servers/({SID})/players")
def _(m, raw, q):
    return players(m.group(1))


@route("POST", rf"/api/servers/({SID})/players")
def _(m, raw, q):
    b = json.loads(raw or b"{}")
    msg = player_action(m.group(1), b.get("action", ""), (b.get("name") or "").strip())
    return {"message": msg}


@route("GET", rf"/api/servers/({SID})/mods")
def _(m, raw, q):
    s = get_server(m.group(1))
    folder, label = mods_info(s)
    if not folder:
        return {"supported": False, "mods": []}
    folder.mkdir(parents=True, exist_ok=True)
    mods = []
    for f in sorted(folder.iterdir(), key=lambda p: p.name.lower()):
        n = f.name
        if n.endswith(".jar") or n.endswith(".jar.disabled"):
            display = n[:-len(".disabled")] if n.endswith(".disabled") else n
            display = display[:-len(".jar")]
            mods.append({"file": n, "enabled": n.endswith(".jar"), "display": display,
                         "size": f"{f.stat().st_size / 1048576:.1f} MB"})
    return {"supported": True, "label": label, "mods": mods}


@route("POST", rf"/api/servers/({SID})/mods")
def _(m, raw, q):
    s = get_server(m.group(1))
    folder, _label = mods_info(s)
    if not folder:
        raise ValueError("This server type doesn't support mods or plugins")
    folder.mkdir(parents=True, exist_ok=True)
    body = json.loads(raw or b"{}")
    act = body.get("action")
    if act == "url":
        url = (body.get("url") or "").strip()
        if not url.startswith("https://"):
            raise ValueError("Paste a direct https:// link to a .jar file")
        fname = safe_name(Path(urlparse(url).path).name)
        if not fname.endswith(".jar"):
            raise ValueError("The link must point to a .jar file")
        download(url, folder / fname)
        return {"ok": True}
    name = safe_name(body.get("name", ""))
    path = folder / name
    if act == "toggle":
        if name.endswith(".jar"):
            path.rename(folder / (name + ".disabled"))
        else:
            path.rename(folder / name[:-len(".disabled")])
    elif act == "delete":
        path.unlink()
    else:
        raise ValueError("Unknown action")
    return {"ok": True}


@route("POST", rf"/api/servers/({SID})/mods/upload")
def _(m, raw, q):
    s = get_server(m.group(1))
    folder, _label = mods_info(s)
    if not folder:
        raise ValueError("This server type doesn't support mods or plugins")
    name = safe_name(q.get("name", [""])[0])
    if not name.endswith(".jar"):
        raise ValueError("Only .jar files can be uploaded")
    folder.mkdir(parents=True, exist_ok=True)
    (folder / name).write_bytes(raw)
    return {"ok": True}


@route("GET", rf"/api/servers/({SID})/modrinth")
def _(m, raw, q):
    s = get_server(m.group(1))
    if s["type"] not in MR_LOADERS:
        raise ValueError("Mods and plugins aren't supported on this server type")
    text = q.get("q", [""])[0].strip()
    params = {"facets": json.dumps(mr_facets(s)), "limit": 24,
              "index": "relevance" if text else "downloads"}
    if text:
        params["query"] = text
    data = http_json(f"{MR_API}/search?{urlencode(params)}")
    folder, _ = mods_info(s)
    track = read_json(tracker_path(s), {})
    hits = []
    for h in data.get("hits", []):
        t = track.get(h["project_id"])
        hits.append({
            "project_id": h["project_id"],
            "title": h.get("title", "Untitled"),
            "description": h.get("description", ""),
            "icon_url": h.get("icon_url") or "",
            "downloads": h.get("downloads", 0),
            "author": h.get("author", ""),
            "installed": bool(t and (folder / t["filename"]).exists()),
        })
    return {"hits": hits, "version": s["version"], "loader": LOADER_NAMES[s["type"]],
            "kind": mr_project_type(s)}


@route("POST", rf"/api/servers/({SID})/modrinth/install")
def _(m, raw, q):
    s = get_server(m.group(1))
    if s["type"] not in MR_LOADERS:
        raise ValueError("Mods and plugins aren't supported on this server type")
    b = json.loads(raw or b"{}")
    pid = b.get("project_id", "")
    if not re.fullmatch(r"[A-Za-z0-9]{6,}", pid):
        raise ValueError("Invalid project")
    files = modrinth_install(s, pid, b.get("title") or pid)
    if not files:
        return {"message": "Already installed"}
    return {"message": f"Installed {', '.join(files)}."}


@route("GET", rf"/api/servers/({SID})/settings")
def _(m, raw, q):
    s = get_server(m.group(1))
    p = read_props(server_dir(s))
    return {"ram": s["ram"], "properties": {k: p.get(k, "") for k in PROP_KEYS}}


@route("POST", rf"/api/servers/({SID})/settings")
def _(m, raw, q):
    sid = m.group(1)
    s = get_server(sid)
    body = json.loads(raw or b"{}")
    ram = int(body.pop("ram", s["ram"]))
    if not 512 <= ram <= 65536:
        raise ValueError("Memory must be between 512 MB and 64 GB")
    updates = {k: str(v).replace("\n", " ") for k, v in body.items() if k in PROP_KEYS}
    if "server-port" in updates and not updates["server-port"].isdigit():
        raise ValueError("Port must be a number")
    if "online-mode" in updates:
        updates["enforce-secure-profile"] = updates["online-mode"]
    write_props(server_dir(s), updates)
    with LOCK:
        items = load_registry()
        for it in items:
            if it["id"] == sid:
                it["ram"] = ram
                if "server-port" in updates:
                    it["port"] = int(updates["server-port"])
        save_registry(items)
    return {"ok": True, "note": "Restart the server to apply your changes."}


def list_packs():
    out = []
    for folder in PACK_DIRS:
        if not folder.exists():
            continue
        for f in sorted(folder.glob("*.zip")):
            try:
                with zipfile.ZipFile(f) as z:
                    m = json.loads(z.read("pack.json").decode("utf-8"))
            except Exception:
                continue
            out.append({
                "file": f.name, "path": str(f), "name": m.get("name", f.stem),
                "type": m.get("type", ""), "version": m.get("version", ""),
                "description": m.get("description", ""),
                "size": f"{f.stat().st_size / 1048576:.0f} MB",
            })
    return out


def import_pack(job, src, name, port, eula):
    dest = BASE / "servers" / job["id"]
    try:
        if not eula:
            raise ValueError("Please accept the Minecraft EULA first")
        with zipfile.ZipFile(src) as z:
            manifest = json.loads(z.read("pack.json").decode("utf-8"))
            if manifest.get("pack_format", 0) > PACK_FORMAT:
                raise ValueError("This pack was made by a newer MCManager. Update MCManager to use it.")
            if manifest.get("type") not in KINDS:
                raise ValueError("This pack has an unknown server type")
            dest.mkdir(parents=True, exist_ok=True)
            root = dest.resolve()
            infos = [i for i in z.infolist() if i.filename != "pack.json"]
            total = max(len(infos), 1)
            for i, info in enumerate(infos):
                target = (dest / info.filename).resolve()
                if not target.is_relative_to(root):
                    raise ValueError("The pack contains unsafe file paths")
                if info.is_dir():
                    target.mkdir(parents=True, exist_ok=True)
                    continue
                target.parent.mkdir(parents=True, exist_ok=True)
                with z.open(info) as sf, open(target, "wb") as out:
                    shutil.copyfileobj(sf, out, 1 << 20)
                job["progress"] = 0.05 + 0.9 * (i + 1) / total
                job["message"] = f"Unpacking server… {int((i + 1) / total * 100)}%"

        (dest / "eula.txt").write_text("# Accepted through MCManager\neula=true\n", encoding="utf-8")
        write_props(dest, {"server-port": str(port)})
        rec = {"id": job["id"], "name": name, "type": manifest["type"],
               "version": manifest["version"], "ram": int(manifest.get("ram", 4096)),
               "port": int(port), "loader_version": manifest.get("loader_version"),
               "description": manifest.get("description", "")}
        with LOCK:
            items = load_registry()
            items.append(rec)
            save_registry(items)
        job.update(status="done", progress=1.0, message="Server imported. It's ready to start.")
    except Exception as e:
        job.update(status="error", message=str(e))


def import_mrpack(job, src, name, port):
    """Import a Modrinth .mrpack using its declared loader, files and overrides."""
    try:
        with zipfile.ZipFile(src) as z:
            try:
                manifest = json.loads(z.read("modrinth.index.json").decode("utf-8"))
            except KeyError:
                raise ValueError("This is not a valid Modrinth .mrpack (missing modrinth.index.json)")
            if manifest.get("formatVersion") != 1:
                raise ValueError("Unsupported Modrinth modpack format")
            deps = manifest.get("dependencies") or {}
            mc = str(deps.get("minecraft") or "")
            if not re.fullmatch(r"\d+\.\d+(?:\.\d+)?", mc):
                raise ValueError("The modpack does not contain a valid Minecraft release version")
            if deps.get("fabric-loader"):
                kind, loader_version = "fabric", str(deps["fabric-loader"])
                if not re.fullmatch(r"[0-9A-Za-z.+_-]{1,40}", loader_version):
                    raise ValueError("The modpack contains an invalid Fabric loader version")
            elif deps.get("neoforge"):
                kind, loader_version = "neoforge", str(deps["neoforge"])
                if not re.fullmatch(r"[0-9A-Za-z.+_-]{1,40}", loader_version):
                    raise ValueError("The modpack contains an invalid NeoForge version")
            elif deps.get("forge"):
                raise ValueError("This modpack uses Forge. This version of MCManager supports Fabric and NeoForge .mrpack files.")
            elif deps.get("quilt-loader"):
                raise ValueError("This modpack uses Quilt. This version of MCManager supports Fabric and NeoForge .mrpack files.")
            else:
                raise ValueError("No supported server loader was found in this modpack")

            # Reject traversal, absolute paths, symlinks and oversized archives before work starts.
            total_unpacked = 0
            for info in z.infolist():
                raw_name = info.filename.replace("\\", "/")
                rel = Path(raw_name)
                mode = (info.external_attr >> 16) & 0o170000
                if rel.is_absolute() or ".." in rel.parts or (rel.parts and ":" in rel.parts[0]) or mode == 0o120000:
                    raise ValueError("The modpack contains an unsafe archive path")
                total_unpacked += info.file_size
                if total_unpacked > 5 * 1024 * 1024 * 1024:
                    raise ValueError("The modpack expands to more than 5 GB; import cancelled")

            job.update(progress=0.03, message=f"Preparing {kind.title()} {loader_version} for Minecraft {mc}…")
            cfg = {"type": kind, "version": mc, "name": name, "port": int(port),
                   "ram": 4096, "eula": True, "skip_world": True, "loader_version": loader_version}
            install(job, cfg)
            if job.get("status") == "error":
                raise RuntimeError(job.get("message", "Server installation failed"))
            job.update(status="running", progress=0.22, message="Downloading required server mods…")
            d = server_dir(get_server(job["id"]))
            root = d.resolve()

            entries = manifest.get("files", [])
            required = [entry for entry in entries
                        if (entry.get("env") or {}).get("server", "required") == "required"]
            for i, entry in enumerate(required):
                rel_name = str(entry.get("path") or "").replace("\\", "/")
                rel = Path(rel_name)
                if not rel_name or rel.is_absolute() or ".." in rel.parts or (rel.parts and ":" in rel.parts[0]):
                    raise ValueError("A modpack file has an unsafe or missing destination path")
                target = (d / rel).resolve()
                if not target.is_relative_to(root):
                    raise ValueError("A modpack file points outside the server folder")
                urls = entry.get("downloads") or []
                if not urls:
                    raise RuntimeError(f"No download URL was provided for required file: {rel.name}")
                url = urls[0]
                if not str(url).startswith("https://"):
                    raise ValueError(f"Refusing a non-HTTPS mod download: {rel.name}")
                target.parent.mkdir(parents=True, exist_ok=True)
                job["message"] = f"Downloading {i + 1}/{len(required)}: {rel.name}"
                download(url, target)
                hashes = entry.get("hashes") or {}
                if hashes:
                    algorithm = "sha512" if hashes.get("sha512") else "sha1" if hashes.get("sha1") else None
                    if algorithm:
                        digest = hashlib.new(algorithm)
                        with open(target, "rb") as downloaded:
                            for chunk in iter(lambda: downloaded.read(1024 * 1024), b""):
                                digest.update(chunk)
                        if digest.hexdigest().lower() != str(hashes[algorithm]).lower():
                            target.unlink(missing_ok=True)
                            raise RuntimeError(f"Checksum verification failed for {rel.name}")
                job["progress"] = 0.22 + 0.58 * (i + 1) / max(len(required), 1)

            # Apply shared overrides, then server-specific overrides (which take precedence).
            for prefix in ("overrides/", "server-overrides/"):
                for info in z.infolist():
                    if not info.filename.startswith(prefix) or info.is_dir():
                        continue
                    rel_name = info.filename[len(prefix):].replace("\\", "/")
                    rel = Path(rel_name)
                    if not rel_name or rel.is_absolute() or ".." in rel.parts or (rel.parts and ":" in rel.parts[0]):
                        raise ValueError("The modpack contains an unsafe override path")
                    if rel.parts[0].lower() in {"eula.txt", "server.properties", "server.jar", "logs", "crash-reports"}:
                        continue
                    target = (d / rel).resolve()
                    if not target.is_relative_to(root):
                        raise ValueError("The modpack contains an unsafe override path")
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with z.open(info) as sf, open(target, "wb") as out:
                        shutil.copyfileobj(sf, out, 1 << 20)

        (d / "eula.txt").write_text("# Accepted through MCManager\neula=true\n", encoding="utf-8")
        write_props(d, {"server-port": str(port), "motd": name})
        job.update(status="done", progress=1.0,
                   message=f"{manifest.get('name') or name} imported. Start the server when ready.")
    except Exception as e:
        try:
            with LOCK:
                save_registry([item for item in load_registry() if item.get("id") != job["id"]])
            shutil.rmtree(BASE / "servers" / job["id"], ignore_errors=True)
        except Exception:
            pass
        job.update(status="error", message=str(e))
    finally:
        try:
            src.unlink(missing_ok=True)
        except Exception:
            pass


@route("POST", r"/api/packs/import-mrpack")
def _(m, raw, q):
    if len(raw) > 512 * 1024 * 1024:
        raise ValueError("The .mrpack file is larger than the 512 MB upload limit")
    filename = (q.get("filename", [""])[0] or "modpack.mrpack").replace("\\", "/").split("/")[-1]
    if not filename.lower().endswith(".mrpack"):
        raise ValueError("Choose a .mrpack file")
    if q.get("eula", [""])[0] != "1":
        raise ValueError("Please accept the Minecraft EULA first")
    port = int(q.get("port", ["25565"])[0])
    if not 1 <= port <= 65535:
        raise ValueError("Port must be between 1 and 65535")
    name = (q.get("name", [""])[0] or "").strip()[:40] or Path(filename).stem
    temp_dir = BASE / "imports"
    temp_dir.mkdir(parents=True, exist_ok=True)
    src = temp_dir / f"{uuidlib.uuid4().hex}.mrpack"
    src.write_bytes(raw)
    sid = uuidlib.uuid4().hex[:10]
    job = {"id": sid, "status": "running", "progress": 0.0, "message": "Uploading modpack…"}
    JOBS[sid] = job
    threading.Thread(target=import_mrpack, args=(job, src, name, port), daemon=True).start()
    return {"id": sid}


@route("GET", r"/api/packs")
def _(m, raw, q):
    return {"packs": list_packs(), "folders": [str(p) for p in PACK_DIRS]}


@route("POST", r"/api/packs/import")
def _(m, raw, q):
    b = json.loads(raw or b"{}")
    src = Path((b.get("path") or "").strip().strip('"'))
    if src.suffix.lower() != ".zip" or not src.is_file():
        raise ValueError("Choose a pack (.zip) file")
    if not b.get("eula"):
        raise ValueError("Please accept the Minecraft EULA first")
    name = (b.get("name") or "").strip()[:40] or src.stem
    sid = uuidlib.uuid4().hex[:10]
    job = {"id": sid, "status": "running", "progress": 0.0, "message": "Starting import…"}
    JOBS[sid] = job
    threading.Thread(target=import_pack,
                     args=(job, src, name, int(b.get("port", 25565)), True),
                     daemon=True).start()
    return {"id": sid}


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass

    def _send(self, code, body, ctype="application/json; charset=utf-8"):
        data = body if isinstance(body, bytes) else body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(data)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(data)

    def _json(self, obj, code=200):
        self._send(code, json.dumps(obj))

    def _dispatch(self, method):
        u = urlparse(self.path)
        path = unquote(u.path)
        if method == "GET" and path == "/":
            return self._send(200, PAGE.encode("utf-8"), "text/html; charset=utf-8")
        length = int(self.headers.get("Content-Length") or 0)
        if method == "POST" and path == "/api/packs/import-mrpack" and length > 512 * 1024 * 1024:
            return self._json({"error": "The .mrpack file is larger than the 512 MB upload limit"}, 413)
        raw = self.rfile.read(length) if length else b""
        for m_, rx, fn in ROUTES:
            if m_ != method:
                continue
            mt = rx.match(path)
            if mt:
                try:
                    res = fn(mt, raw, parse_qs(u.query))
                    if isinstance(res, Raw):
                        return self._send(200, res.data, res.ctype)
                    return self._json(res)
                except KeyError as e:
                    return self._json({"error": str(e.args[0]) if e.args else "Not found"}, 404)
                except Exception as e:
                    return self._json({"error": str(e) or "Something went wrong"}, 400)
        self._json({"error": "Not found"}, 404)

    def do_GET(self):
        self._dispatch("GET")

    def do_POST(self):
        self._dispatch("POST")

    def do_DELETE(self):
        self._dispatch("DELETE")


# ----------------------------------------------------------------------------
# Web UI
# ----------------------------------------------------------------------------
PAGE = r'''<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<title>MCManager</title>
<style>
:root{--bg:#0c0f16;--panel:#131824;--panel2:#1a2132;--line:#252d40;--text:#e7eaf3;--muted:#8b94aa;--green:#4ade80;--blue:#60a5fa;--red:#f87171;--amber:#fbbf24;--r:14px}
*{box-sizing:border-box}
body{margin:0;background:radial-gradient(1200px 600px at 20% -10%,#1b2540 0,transparent 60%),var(--bg);color:var(--text);font:15px/1.5 Inter,system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;min-height:100vh}
.app{display:grid;grid-template-columns:280px 1fr;min-height:100vh}
.side{background:rgba(19,24,36,.85);border-right:1px solid var(--line);padding:22px 16px;display:flex;flex-direction:column;gap:12px}
.brand{display:flex;gap:12px;align-items:center;margin-bottom:6px}
.brand small{display:block;color:var(--muted)}
.logo{width:42px;height:42px;border-radius:12px;background:linear-gradient(135deg,#4ade80,#22c55e 40%,#3b82f6);display:grid;place-items:center;font-size:22px;box-shadow:0 8px 24px rgba(74,222,128,.25)}
.logo.big{width:72px;height:72px;font-size:36px;margin:0 auto 18px;border-radius:20px}
.label{font-size:12px;text-transform:uppercase;letter-spacing:.08em;color:var(--muted);margin-top:10px}
.list{display:flex;flex-direction:column;gap:6px;overflow:auto}
.srv{display:flex;gap:10px;align-items:center;background:transparent;border:1px solid transparent;color:var(--text);padding:10px;border-radius:12px;cursor:pointer;text-align:left;font:inherit}
.srv:hover{background:var(--panel2)}
.srv.active{background:var(--panel2);border-color:var(--line)}
.srv small{display:block;color:var(--muted);font-size:12px}
.grow{flex:1;min-width:0}
.avwrap{position:relative;flex:none}
.av{width:36px;height:36px;border-radius:9px;image-rendering:pixelated;display:block;object-fit:cover}
.av.ph{display:grid;place-items:center;background:var(--panel);border:1px solid var(--line);font-size:16px}
.dot{width:10px;height:10px;border-radius:50%;background:#555;flex:none;display:inline-block}
.avwrap .dot{position:absolute;right:-3px;bottom:-3px;border:2px solid var(--panel)}
.dot.running{background:var(--green);box-shadow:0 0 10px var(--green)}
.dot.starting,.dot.warnd{background:var(--amber)}
.sys{margin-top:auto;font-size:13px;color:var(--muted);display:flex;gap:8px;align-items:center;flex-wrap:wrap}
.sys a{color:var(--blue)}
.main{padding:28px 36px;min-width:0}
h1{margin:0;font-size:28px;letter-spacing:-.02em}
h3{margin:0 0 8px;font-size:16px}
.muted{color:var(--muted)}
.small{font-size:13px}
.block{display:block}
.head{display:flex;justify-content:space-between;gap:16px;align-items:flex-start;flex-wrap:wrap}
.headinfo{display:flex;gap:16px;align-items:center}
.hicon{width:56px;height:56px;border-radius:14px;image-rendering:pixelated;border:1px solid var(--line);flex:none}
.title{display:flex;align-items:center;gap:12px;flex-wrap:wrap}
.pill{font-size:12px;padding:4px 10px;border-radius:99px;background:#2a2f3d;color:var(--muted)}
.pill.running{background:rgba(74,222,128,.15);color:var(--green)}
.pill.starting{background:rgba(251,191,36,.15);color:var(--amber)}
.ctl{display:flex;gap:8px;flex-wrap:wrap}
.tabs{display:flex;gap:4px;margin:22px 0 18px;border-bottom:1px solid var(--line);overflow:auto}
.tabs button{background:none;border:0;color:var(--muted);padding:10px 14px;font:inherit;cursor:pointer;border-bottom:2px solid transparent;white-space:nowrap}
.tabs button.on{color:var(--text);border-color:var(--green)}
.btn{background:var(--panel2);color:var(--text);border:1px solid var(--line);border-radius:10px;padding:9px 14px;font:inherit;cursor:pointer;transition:.15s;white-space:nowrap}
.btn:hover{border-color:#3a4560;transform:translateY(-1px)}
.btn:disabled{opacity:.5;cursor:default;transform:none}
.btn.primary{background:linear-gradient(135deg,#22c55e,#16a34a);border-color:transparent;color:#04130a;font-weight:600}
.btn.good{background:rgba(74,222,128,.15);color:var(--green);border-color:rgba(74,222,128,.3)}
.btn.bad{color:var(--red);border-color:rgba(248,113,113,.3)}
.btn.ghost{background:transparent}
.btn.small{padding:6px 10px;font-size:13px}
.btn.big{padding:14px 22px;font-size:16px}
.card{background:linear-gradient(180deg,var(--panel2),var(--panel));border:1px solid var(--line);border-radius:var(--r);padding:18px 20px;margin-bottom:14px}
.stats{display:grid;grid-template-columns:repeat(auto-fit,minmax(170px,1fr));gap:12px;margin-bottom:14px}
.stat{background:var(--panel);border:1px solid var(--line);border-radius:var(--r);padding:16px}
.stat small{color:var(--muted);display:block}
.stat b{font-size:20px}
.stat b.running{color:var(--green)}
.stat b.stopped{color:var(--muted)}
code,.log{font-family:ui-monospace,Menlo,Consolas,monospace}
code{background:#0b0e15;border:1px solid var(--line);padding:4px 8px;border-radius:8px;font-size:14px}
.copy{display:flex;gap:10px;align-items:center;margin:10px 0;flex-wrap:wrap}
.rowline{display:flex;gap:16px;align-items:center;justify-content:space-between}
.path{word-break:break-all;display:block;margin-top:6px}
.danger-zone{border-color:rgba(248,113,113,.25)}
.logo-preview{width:64px;height:64px;border-radius:12px;image-rendering:pixelated;border:1px solid var(--line);flex:none}
.console{display:flex;flex-direction:column;gap:10px}
.log{background:#080a0f;border:1px solid var(--line);border-radius:var(--r);height:56vh;overflow:auto;padding:14px;margin:0;font-size:13px;line-height:1.55;white-space:pre-wrap;color:#c8d0e0}
.cmd{display:flex;gap:10px;align-items:center;background:var(--panel);border:1px solid var(--line);border-radius:12px;padding:8px 8px 8px 14px}
.cmd span{color:var(--green);font-family:monospace}
.cmd input{border:0;background:transparent}
input,select,textarea{background:#0b0e15;border:1px solid var(--line);color:var(--text);border-radius:10px;padding:9px 12px;font:inherit;width:100%;outline:none}
textarea{resize:vertical}
input:focus,select:focus,textarea:focus{border-color:var(--blue)}
label{display:block;font-size:13px;color:var(--muted);margin:12px 0 6px}
.row{display:grid;grid-template-columns:1fr 1fr;gap:14px}
.check{display:flex;gap:8px;align-items:center;color:var(--text);margin-top:16px}
.check input{width:auto}
.addrow{display:flex;gap:10px;align-items:center;flex-wrap:wrap}
.addrow input{flex:1;min-width:200px}
.note{margin:10px 2px}
.tbl{width:100%;border-collapse:collapse}
.tbl th{text-align:left;color:var(--muted);font-size:12px;text-transform:uppercase;letter-spacing:.06em;padding:8px}
.tbl td{padding:12px 8px;border-top:1px solid var(--line);vertical-align:middle}
.acts{text-align:right;white-space:nowrap}
.acts .btn{margin-left:4px}
.chips{display:flex;gap:6px;flex-wrap:wrap}
.chip{font-size:12px;padding:3px 9px;border-radius:99px;background:#252d40;color:var(--muted);display:inline-block}
.chip.good{background:rgba(74,222,128,.15);color:var(--green)}
.chip.warn{background:rgba(251,191,36,.15);color:var(--amber)}
.chip.bad{background:rgba(248,113,113,.15);color:var(--red)}
.mod{display:flex;align-items:center;gap:14px;padding:12px 0}
.mod+.mod{border-top:1px solid var(--line)}
.mod.off b{color:var(--muted);text-decoration:line-through}
.hit{display:flex;gap:14px;align-items:center;padding:14px 0}
.hit+.hit{border-top:1px solid var(--line)}
.hit img{width:52px;height:52px;border-radius:10px;flex:none;background:var(--panel2);object-fit:cover}
.hit p{margin:4px 0 0}
.pack{width:100%;background:none;border:1px solid transparent;color:inherit;text-align:left;cursor:pointer;font:inherit;border-radius:12px;padding:10px;display:flex;gap:14px;align-items:center}
.pack:hover{background:var(--panel2)}
.pack.on{background:var(--panel2);border-color:var(--green)}
.pack .av{width:44px;height:44px;font-size:22px}
.switch{width:44px;height:24px;border-radius:99px;border:0;background:#2a3246;position:relative;cursor:pointer;flex:none}
.switch::after{content:"";position:absolute;top:3px;left:3px;width:18px;height:18px;border-radius:50%;background:#cbd5e1;transition:.2s}
.switch.on{background:var(--green)}
.switch.on::after{left:23px;background:#04130a}
.chart{width:100%;height:120px;background:#0b0e15;border-radius:10px;border:1px solid var(--line);display:block}
.empty{text-align:center;color:var(--muted);padding:40px;border:1px dashed var(--line);border-radius:var(--r)}
.hero{text-align:center;padding:60px 20px}
.hero p{max-width:520px;margin:10px auto 24px}
.features{display:grid;grid-template-columns:repeat(auto-fit,minmax(220px,1fr));gap:14px;text-align:left;margin-top:40px}
.modal{position:fixed;inset:0;background:rgba(3,5,10,.6);backdrop-filter:blur(6px);display:grid;place-items:center;padding:20px;z-index:10}
.modal[hidden]{display:none}
.modal-card{width:min(640px,100%);max-height:92vh;overflow:auto;margin:0;background:var(--panel);box-shadow:0 30px 80px rgba(0,0,0,.5)}
.mhead{display:flex;justify-content:space-between;align-items:center;margin-bottom:6px}
.mhead h2{margin:0;font-size:22px}
.x{background:none;border:0;color:var(--muted);font-size:18px;cursor:pointer}
.types{display:grid;grid-template-columns:repeat(auto-fit,minmax(200px,1fr));gap:10px}
.type{text-align:left;background:var(--panel2);border:1px solid var(--line);border-radius:12px;padding:12px;color:var(--text);cursor:pointer;font:inherit;display:flex;flex-direction:column;gap:4px}
.type small{color:var(--muted)}
.type.on{border-color:var(--green);box-shadow:0 0 0 1px var(--green) inset}
.progress{height:10px;background:#0b0e15;border-radius:99px;overflow:hidden;margin:14px 0 4px;border:1px solid var(--line)}
.progress div{height:100%;width:0;background:linear-gradient(90deg,#22c55e,#3b82f6);transition:width .4s}
.actions{display:flex;justify-content:flex-end;gap:10px;margin-top:20px}
.toast{position:fixed;bottom:24px;right:24px;background:var(--panel2);border:1px solid var(--line);padding:12px 16px;border-radius:12px;transform:translateY(120px);transition:.3s;opacity:0;z-index:20;max-width:380px}
.toast.show{transform:none;opacity:1}
.toast.bad{border-color:rgba(248,113,113,.5);color:#fecaca}
a{color:var(--blue)}
@media (max-width:820px){.app{grid-template-columns:1fr}.side{border-right:0;border-bottom:1px solid var(--line)}.main{padding:20px}.row{grid-template-columns:1fr}}
/* ================= Minecraft theme (original art, inspired by the block-game look) ================= */
body{font-family:"VT323",ui-monospace,Consolas,monospace;font-size:21px;line-height:1.2;color:#fff;text-shadow:2px 2px 0 #222;
  background-color:#5d3f24;background-image:repeating-conic-gradient(#6e4b2c 0 25%,#5a3b22 0 50%,#7a5331 0 75%,#4f3320 0);background-size:48px 48px}
body::before{content:"";position:fixed;inset:0;background:rgba(0,0,0,.4);pointer-events:none;z-index:-1}
h1,h3,.brand b,.pill,.tabs button,.btn,.srv b,.toast,.label{font-family:"Press Start 2P",ui-monospace,monospace;text-shadow:2px 2px 0 #3f3f3f}
h1{font-size:18px;line-height:1.4}
h3{font-size:12px;color:#ffff55;line-height:1.5}
.muted{color:#b5b5b5}
.label{font-size:9px;color:#ffff55;letter-spacing:0;text-transform:none}
.side{background:#262626;border-right:0;box-shadow:inset -4px 0 0 #111,inset -6px 0 0 #4a4a4a}
.brand small{font-size:18px}
.logo{border-radius:0;background:linear-gradient(180deg,#6cb33f 0 30%,#8a5a34 30%);box-shadow:inset -4px -4px 0 #4e3219,inset 4px 4px 0 #9ad861,0 0 0 2px #000}
.logo.big{box-shadow:inset -8px -8px 0 #4e3219,inset 8px 8px 0 #9ad861,0 0 0 4px #000}
.btn{border:0;border-radius:0;background:#8b8b8b;color:#fff;font-size:10px;padding:10px 12px;line-height:1.4;transform:none;box-shadow:inset -4px -4px 0 #373737,inset 4px 4px 0 #c6c6c6,0 0 0 2px #000}
.btn:hover:not(:disabled){transform:none;background:#a4a4f8;color:#ffffa0;box-shadow:inset -4px -4px 0 #4a4a9c,inset 4px 4px 0 #e0e0ff,0 0 0 2px #000}
.btn:active:not(:disabled){transform:translateY(2px);box-shadow:inset 4px 4px 0 #373737,0 0 0 2px #000}
.btn:disabled{background:#5c5c5c;color:#9a9a9a;box-shadow:inset -4px -4px 0 #2e2e2e,inset 4px 4px 0 #6e6e6e,0 0 0 2px #000;opacity:1}
.btn.primary,.btn.good{background:#5aa535;color:#fff;box-shadow:inset -4px -4px 0 #2f5c1b,inset 4px 4px 0 #9be06c,0 0 0 2px #000}
.btn.primary:hover:not(:disabled),.btn.good:hover:not(:disabled){background:#6fc042;color:#ffffa0}
.btn.bad{background:#a83a3a;box-shadow:inset -4px -4px 0 #5a1d1d,inset 4px 4px 0 #e27d7d,0 0 0 2px #000}
.btn.bad:hover:not(:disabled){background:#c94d4d;color:#ffe0a0}
.btn.ghost{background:#2b2b2b;box-shadow:inset -4px -4px 0 #111,inset 4px 4px 0 #555,0 0 0 2px #000}
.btn.ghost:hover:not(:disabled){background:#3d3d3d}
.btn.small{font-size:9px;padding:7px 8px}
.btn.big{font-size:14px;padding:16px 22px}
.card,.stat,.modal-card{background:#2c2c2c;border:0;border-radius:0;box-shadow:inset 4px 4px 0 #4b4b4b,inset -4px -4px 0 #161616,0 0 0 3px #000}
.card{padding:20px 22px}
.danger-zone{box-shadow:inset 4px 4px 0 #4b4b4b,inset -4px -4px 0 #161616,0 0 0 3px #a33}
.stat small{font-size:18px;color:#b5b5b5}
.stat b{font-family:"Press Start 2P",monospace;font-size:14px;text-shadow:2px 2px 0 #3f3f3f}
.stat b.running{color:#55ff55}
.stat b.stopped{color:#aaa}
input,select,textarea{background:#000;border:0;border-radius:0;color:#fff;font-family:"VT323",monospace;font-size:21px;box-shadow:inset 3px 3px 0 #373737,inset -3px -3px 0 #8b8b8b,0 0 0 2px #000}
input:focus,select:focus,textarea:focus{box-shadow:inset 3px 3px 0 #373737,inset -3px -3px 0 #8b8b8b,0 0 0 2px #fff}
label{font-size:19px;color:#e0e0e0}
a{color:#7fdcff}
code{background:#000;border:0;border-radius:0;color:#55ff55;font-family:"VT323",monospace;font-size:20px;padding:4px 8px;box-shadow:0 0 0 2px #000}
.tabs{border-bottom:0;gap:8px;margin:20px 0 18px;padding-bottom:4px}
.tabs button{border:0;border-radius:0;background:#5a5a5a;color:#fff;font-size:9px;padding:10px 12px;box-shadow:inset -3px -3px 0 #2e2e2e,inset 3px 3px 0 #8a8a8a,0 0 0 2px #000}
.tabs button:hover{background:#7a7ac8;color:#ffffa0}
.tabs button.on{background:#8b8b8b;color:#ffff55;box-shadow:inset -3px -3px 0 #373737,inset 3px 3px 0 #fff,0 0 0 2px #000}
.srv{border:0;border-radius:0;color:#fff}
.srv:hover{background:#3d3d3d}
.srv.active{background:#4a4a4a;border:0;box-shadow:inset 3px 3px 0 #6e6e6e,inset -3px -3px 0 #222}
.srv b{font-size:10px;line-height:1.5}
.srv small{font-size:18px;color:#bdbdbd}
.av{border-radius:0;box-shadow:0 0 0 2px #000}
.av.ph{background:#4a4a4a}
.dot{border-radius:0}
.dot.running{background:#55ff55;box-shadow:0 0 0 2px #000,0 0 8px #55ff55}
.avwrap .dot{border:0;box-shadow:0 0 0 2px #000}
.pill{border-radius:0;font-size:9px;padding:7px 9px;background:#555;color:#fff;box-shadow:inset -3px -3px 0 #2a2a2a,0 0 0 2px #000}
.pill.running{background:#3f8a2c}
.pill.starting{background:#b38a1e}
.chip{border-radius:0;font-family:"VT323",monospace;font-size:19px;text-shadow:none;padding:1px 8px;background:#555;color:#fff;box-shadow:0 0 0 2px #000}
.chip.good{background:#3f8a2c}
.chip.warn{background:#b38a1e}
.chip.bad{background:#a83a3a}
.switch{border-radius:0;width:50px;height:28px;background:#555;box-shadow:inset -3px -3px 0 #2a2a2a,inset 3px 3px 0 #8a8a8a,0 0 0 2px #000}
.switch::after{border-radius:0;width:20px;height:20px;top:4px;left:4px;background:#cfcfcf;box-shadow:inset -3px -3px 0 #8a8a8a}
.switch.on{background:#3f8a2c}
.switch.on::after{left:26px;background:#fff}
.progress{border:0;border-radius:0;background:#000;box-shadow:inset 3px 3px 0 #373737,0 0 0 2px #000}
.progress div{background:repeating-linear-gradient(90deg,#55b33a 0 10px,#3c8a2a 10px 12px)}
.modal{background:rgba(0,0,0,.65);backdrop-filter:none}
.toast{border:0;border-radius:0;background:#2c2c2c;box-shadow:inset 3px 3px 0 #4b4b4b,inset -3px -3px 0 #161616,0 0 0 3px #000;font-size:9px;max-width:420px;line-height:1.7;color:#ffffa0}
.toast.bad{color:#ff8080}
.empty{border:3px dashed #5a5a5a;border-radius:0;color:#bdbdbd;font-size:22px}
.log{border:0;border-radius:0;background:#000;font-size:19px;color:#e6e6e6;box-shadow:inset 3px 3px 0 #373737,0 0 0 2px #000}
.tbl th{color:#ffff55;font-family:"Press Start 2P",monospace;font-size:8px;text-transform:none;letter-spacing:0}
.tbl td,.mod+.mod,.hit+.hit{border-top:2px solid #3a3a3a}
.type{border:0;border-radius:0;background:#8b8b8b;color:#fff;box-shadow:inset -4px -4px 0 #373737,inset 4px 4px 0 #c6c6c6,0 0 0 2px #000}
.type small{color:#222}
.type.on{background:#4f9a2c;box-shadow:inset -4px -4px 0 #2b5a18,inset 4px 4px 0 #9be06c,0 0 0 2px #ffff55}
.hicon,.logo-preview{border-radius:0;border:0;box-shadow:0 0 0 2px #000}
.hero p{font-size:23px}
.features .card h3{font-size:10px}
.sys{font-size:18px}
.sound-toggle{position:fixed;top:12px;right:12px;z-index:50;border:0;border-radius:0;background:#8b8b8b;color:#fff;font-family:"Press Start 2P",monospace;font-size:8px;padding:8px 10px;cursor:pointer;box-shadow:inset -3px -3px 0 #373737,inset 3px 3px 0 #c6c6c6,0 0 0 2px #000;text-shadow:2px 2px 0 #3f3f3f}
.sound-toggle:hover{background:#a4a4f8;color:#ffffa0}
::-webkit-scrollbar{width:14px;height:14px}
::-webkit-scrollbar-track{background:#1e1e1e}
::-webkit-scrollbar-thumb{background:#8b8b8b;box-shadow:inset -2px -2px #373737,inset 2px 2px #fff}

/* Clean, responsive interface refresh */
:root{color-scheme:dark;--bg:#10141c;--panel:#171e29;--panel2:#202a38;--line:#303d50;--text:#edf2f8;--muted:#9aa9bc;--green:#65d99a;--blue:#78b7ff;--red:#ff8585;--amber:#f4c66b;--r:14px}
*{box-sizing:border-box}
body{margin:0;min-height:100vh;background:var(--bg);color:var(--text);font:15px/1.55 system-ui,-apple-system,"Segoe UI",sans-serif;text-shadow:none}
.app{display:grid;grid-template-columns:minmax(230px,270px) minmax(0,1fr);min-height:100vh;max-width:1600px;margin:0 auto;background:var(--bg)}
.side{position:sticky;top:0;height:100vh;overflow:auto;background:#141b25;border:0;border-right:1px solid var(--line);box-shadow:none;padding:22px 16px;gap:12px}
.brand{padding:4px 5px 12px}.brand b{font:700 17px/1.3 system-ui,sans-serif;text-shadow:none}.brand small{font:12px system-ui,sans-serif;color:var(--muted)}
.logo,.logo.big{border:0;border-radius:12px;background:#263b32;color:#9ce8ba;box-shadow:none}
.label{font:600 11px system-ui,sans-serif;color:var(--muted);letter-spacing:.1em;text-transform:uppercase;margin:10px 5px 2px}
.list{gap:5px;max-height:calc(100vh - 250px)}
.srv{border:1px solid transparent;border-radius:10px;padding:10px;color:var(--text);font:inherit;text-shadow:none}.srv b{font:600 13px system-ui,sans-serif;text-shadow:none}.srv small{font:12px system-ui,sans-serif;color:var(--muted)}
.srv:hover,.srv.active{background:#202c39;border-color:#34465b;box-shadow:none}
.av,.av.ph{border-radius:9px;box-shadow:none}.dot{border-radius:50%;box-shadow:none}.avwrap .dot{border:2px solid #141b25;box-shadow:none}
.sys{font:12px system-ui,sans-serif;color:var(--muted);margin-top:auto}.sys a,a{color:var(--blue)}
.main{padding:clamp(18px,3vw,38px);min-width:0;max-width:1200px;width:100%;margin:0 auto}
h1{font:700 clamp(22px,2.4vw,30px)/1.25 system-ui,sans-serif;letter-spacing:-.03em;text-shadow:none}h3{font:650 16px/1.35 system-ui,sans-serif;color:var(--text);text-shadow:none;margin:0 0 8px}
.muted{color:var(--muted)}.small{font-size:13px}.head{gap:18px;align-items:center}.headinfo{min-width:0}.hicon{border-radius:12px;box-shadow:none}.title{gap:9px}.pill,.chip{font:600 11px system-ui,sans-serif;text-shadow:none;border-radius:99px;padding:5px 9px;box-shadow:none}
.ctl{gap:8px}.btn{font:600 13px system-ui,sans-serif;text-shadow:none;border:1px solid var(--line);border-radius:9px;background:#202a38;color:var(--text);padding:9px 13px;box-shadow:none;transition:background .15s,border-color .15s}.btn:hover:not(:disabled){transform:none;background:#2a394b;border-color:#50657d;color:var(--text);box-shadow:none}.btn.primary,.btn.good{background:#26784e;border:1px solid #348c60;color:#fff;box-shadow:none}.btn.primary:hover:not(:disabled),.btn.good:hover:not(:disabled){background:#30945f}.btn.bad{background:#39252a;color:#ffaaaa;border:1px solid #714047;box-shadow:none}.btn.ghost{background:transparent}.btn.small{font-size:12px;padding:7px 10px}.btn.big{font-size:14px;padding:12px 18px}
.tabs{display:flex;gap:5px;margin:20px 0 18px;padding:0 0 7px;border-bottom:1px solid var(--line);overflow-x:auto;scrollbar-width:thin}.tabs button{font:600 13px system-ui,sans-serif;text-shadow:none;border:0;border-radius:8px;background:transparent;color:var(--muted);padding:9px 12px;box-shadow:none}.tabs button:hover,.tabs button.on{background:#202c39;color:var(--text);border:0;box-shadow:none}
.card,.stat,.modal-card{background:var(--panel);border:1px solid var(--line);border-radius:13px;box-shadow:none;padding:17px 18px}.stats{gap:10px}.stat{background:#141b25}.stat small{font-size:12px}.stat b{font:700 19px system-ui,sans-serif;text-shadow:none}.stat b.running{color:var(--green)}
input,select,textarea{width:100%;min-width:0;background:#101722;color:var(--text);border:1px solid var(--line);border-radius:9px;padding:10px 11px;font:14px system-ui,sans-serif;box-shadow:none}input:focus,select:focus,textarea:focus{outline:2px solid #4779a8;outline-offset:1px;box-shadow:none}label{font:600 12px system-ui,sans-serif;color:var(--muted)}.row{grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}.check{align-items:flex-start;gap:9px}.check input{margin-top:4px}.copy{min-width:0}.copy code{overflow-wrap:anywhere}.log{height:min(58vh,620px);font:12px/1.55 ui-monospace,Consolas,monospace;border-radius:10px;box-shadow:none}.cmd{border-radius:10px}.cmd input{box-shadow:none}.chart{border-radius:10px}.empty{border-radius:12px;font-size:14px;padding:24px}.hero{padding:clamp(28px,7vh,72px) 12px}.hero p{font-size:15px;max-width:560px}.hero .logo.big{width:62px;height:62px;font-size:30px;margin-bottom:16px}.features{margin-top:28px;gap:12px}.features .card h3{font-size:15px}.modal{padding:14px}.modal-card{width:min(680px,100%);max-height:90dvh}.mhead h2{font:700 20px system-ui,sans-serif;text-shadow:none}.type{font:600 13px system-ui,sans-serif;text-shadow:none;background:#1b2532;border:1px solid var(--line);border-radius:10px;box-shadow:none}.type small{font:12px/1.45 system-ui,sans-serif;color:var(--muted)}.type.on{background:#20382e;border-color:#438d68;box-shadow:0 0 0 1px #438d68 inset}.type b{font:650 13px system-ui,sans-serif;text-shadow:none}.progress{border-radius:99px;box-shadow:none}.progress div{background:var(--green)}.toast{font:13px system-ui,sans-serif;text-shadow:none;border-radius:10px;box-shadow:0 8px 30px #0008;background:#263342;border:1px solid #45596e;max-width:min(420px,calc(100vw - 28px));right:14px;bottom:14px}.toast.bad{color:#ffd2d2}.danger-zone{border-color:#674047}.logo-preview{border-radius:10px;box-shadow:none}.switch{border-radius:99px;box-shadow:none}.switch::after{border-radius:50%;box-shadow:none}.sound-toggle{display:none!important}
@media(max-width:900px){.app{grid-template-columns:1fr}.side{position:relative;height:auto;max-height:none;overflow:visible;border-right:0;border-bottom:1px solid var(--line);padding:12px 14px;gap:9px}.brand{padding:0 2px 4px}.side>.btn{width:100%}.label{margin:5px 3px 0}.list{display:flex;flex-direction:row;overflow-x:auto;overflow-y:hidden;max-height:none;padding:2px 1px 7px}.srv{flex:0 0 auto;min-width:175px;max-width:220px}.sys{margin-top:0}.main{padding:20px 16px 34px}.head{align-items:flex-start}.ctl{width:100%}.ctl .btn{flex:1}}
@media(max-width:560px){.main{padding:16px 12px 28px}.headinfo{gap:11px;align-items:flex-start}.hicon{width:44px;height:44px}.title{gap:7px}.title h1{font-size:21px}.ctl{display:grid;grid-template-columns:repeat(2,minmax(0,1fr))}.ctl .btn{width:100%;white-space:normal}.tabs{margin:15px 0}.tabs button{padding:8px 10px;font-size:12px}.row{grid-template-columns:1fr}.card,.stat{padding:14px}.stats{grid-template-columns:repeat(2,minmax(0,1fr))}.stat b{font-size:16px}.actions{flex-wrap:wrap}.actions .btn{flex:1}.modal-card{padding:15px}.types{grid-template-columns:1fr}.log{height:48vh}.hero{padding:28px 4px}.features{grid-template-columns:1fr}.toast{left:12px;right:12px;bottom:12px;max-width:none}}
@media(prefers-reduced-motion:reduce){*,*::before,*::after{scroll-behavior:auto!important;transition:none!important;animation:none!important}}

</style>
</head>
<body>
<div class="app">
  <aside class="side">
    <div class="brand"><div class="logo">⛏</div><div><b>MCManager</b><small>Server launcher</small></div></div>
    <button class="btn primary block" data-do="newserver">+ New server</button>
    <button class="btn block" data-do="packs">📦 Install from pack (offline)</button>
    <div class="label">Your servers</div>
    <div id="serverList" class="list"></div>
    <div class="sys" id="sys"></div>
  </aside>
  <main class="main" id="main"></main>
</div>
<div class="modal" id="modal" hidden><div class="card modal-card" id="modalCard"></div></div>
<div class="toast" id="toast"></div>

<script>
const TYPES = {
  vanilla: {name: "Vanilla", desc: "Official Mojang server. Pure Minecraft, no mods or plugins."},
  paper: {name: "Paper", desc: "Fast and optimized. Runs plugins. Best choice for most servers.", rec: true},
  purpur: {name: "Purpur", desc: "Paper with extra gameplay options. Runs plugins."},
  fabric: {name: "Fabric", desc: "Lightweight mod loader. Runs Fabric mods."},
  neoforge: {name: "NeoForge", desc: "Mod loader for Forge-style mods and modpacks. Needs Java and a few minutes to install."}
};
const BASE_TABS = [["overview","Overview"],["perf","Performance"],["console","Console"],["players","Players"],["mods","Mods & plugins"],["browse","Browse Modrinth"],["settings","Settings"]];
const RAMS = [[1024,"1 GB"],[2048,"2 GB"],[4096,"4 GB"],[6144,"6 GB"],[8192,"8 GB"],[12288,"12 GB"]];
const FIELDS = [
  ["motd","Message of the day (server list)","text"],
  ["max-players","Max players","number"],
  ["difficulty","Difficulty",["peaceful","easy","normal","hard"]],
  ["gamemode","Default game mode",["survival","creative","adventure","spectator"]],
  ["pvp","PvP",["true","false"]],
  ["white-list","Whitelist only",["true","false"]],
  ["view-distance","View distance","number"],
  ["allow-flight","Allow flight",["true","false"]],
  ["server-port","Port","number"]
];
const S = {servers: [], id: null, tab: "overview", versions: {}, form: {type: "paper"}, lastStatus: null, mrq: ""};

const $ = s => document.querySelector(s);
const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&":"&amp;","<":"&lt;",">":"&gt;",'"':"&quot;","'":"&#39;"}[c]));
const statusLabel = s => ({running: "Running", starting: "Starting…", stopped: "Stopped"})[s] || s;
const current = () => S.servers.find(s => s.id === S.id);
const iconUrl = s => `/api/servers/${s.id}/icon?v=${s.icon_rev}`;
const fmtNum = n => n >= 1e6 ? (n/1e6).toFixed(1)+"M" : n >= 1e3 ? (n/1e3).toFixed(1)+"K" : String(n);
const tabsFor = s => BASE_TABS.filter(([k]) => k !== "browse" || (s.type !== "vanilla"));

async function api(path, method = "GET", body) {
  const opt = {method, headers: {}};
  if (body !== undefined) { opt.headers["Content-Type"] = "application/json"; opt.body = JSON.stringify(body); }
  const r = await fetch(path, opt);
  const d = await r.json().catch(() => ({}));
  if (!r.ok) throw new Error(d.error || `Error ${r.status}`);
  return d;
}

function toast(msg, bad) {
  const t = $("#toast");
  t.textContent = msg;
  t.className = "toast show" + (bad ? " bad" : "");
  if (window.SFX) (bad ? SFX.error() : SFX.ping());
  clearTimeout(toast.t);
  toast.t = setTimeout(() => t.className = "toast", 3600);
}

/* ---------- sidebar ---------- */
function avatar(s) {
  const img = s.has_icon ? `<img class="av" src="${iconUrl(s)}" alt="">` : `<span class="av ph">⛏</span>`;
  return `<span class="avwrap">${img}<i class="dot ${s.status}"></i></span>`;
}

function renderList() {
  $("#serverList").innerHTML = S.servers.length ? S.servers.map(s => `
    <button class="srv ${s.id === S.id ? "active" : ""}" data-id="${esc(s.id)}">
      ${avatar(s)}
      <span class="grow"><b>${esc(s.name)}</b><small>${esc(TYPES[s.type]?.name || s.type)} · ${esc(s.version)}</small></span>
    </button>`).join("") : `<p class="muted small">No servers yet.</p>`;
}

function select(id) {
  S.id = id;
  S.tab = "overview";
  renderList();
  renderMain();
}

/* ---------- main area ---------- */
function welcome() {
  return `<div class="hero">
    <div class="logo big">⛏</div>
    <h1>Welcome to MCManager</h1>
    <p class="muted">Create, run and manage Minecraft servers without touching the command line.</p>
    <button class="btn primary big" data-do="newserver">Create your first server</button>
    <div class="features">
      <div class="card"><h3>Automatic install</h3><p class="muted small">Pick a version. We download the right files, accept the setup and generate your world.</p></div>
      <div class="card"><h3>Mods &amp; plugins</h3><p class="muted small">Search Modrinth for versions that match your server, and install them in one click.</p></div>
      <div class="card"><h3>Performance &amp; players</h3><p class="muted small">Watch CPU, memory and TPS live, and manage operators, the whitelist and bans.</p></div>
    </div></div>`;
}

function renderMain() {
  const s = current();
  const m = $("#main");
  if (!s) { S.lastStatus = null; m.innerHTML = welcome(); return; }
  S.lastStatus = s.status;
  const controls = s.status === "stopped"
    ? `<button class="btn good" data-do="act" data-act="start">▶ Start</button>`
    : `<button class="btn" data-do="act" data-act="restart">↻ Restart</button>
       <button class="btn bad" data-do="act" data-act="stop">■ Stop</button>
       <button class="btn bad ghost" data-do="act" data-act="kill">Force stop</button>`;
  m.innerHTML = `
    <header class="head">
      <div class="headinfo">
        ${s.has_icon ? `<img class="hicon" src="${iconUrl(s)}" alt="">` : `<div class="hicon av ph">⛏</div>`}
        <div>
          <div class="title"><h1>${esc(s.name)}</h1><span class="pill ${s.status}">${statusLabel(s.status)}</span>
            ${s.online_mode ? "" : '<span class="chip warn">Offline mode</span>'}</div>
          <p class="muted">${esc(TYPES[s.type]?.name || s.type)} ${esc(s.version)} · port ${s.port} · ${Math.round(s.ram / 1024)} GB RAM</p>
          ${s.description ? `<p class="small">${esc(s.description)}</p>` : ""}
        </div>
      </div>
      <div class="ctl">${controls}</div>
    </header>
    <nav class="tabs">${tabsFor(s).map(([k, n]) => `<button data-tab="${k}" class="${S.tab === k ? "on" : ""}">${n}</button>`).join("")}</nav>
    <section id="panel"></section>
    <input type="file" id="iconIn" accept="image/png" hidden>`;
  buildPanel(s);
}

function buildPanel(s) {
  const p = $("#panel");
  switch (S.tab) {
    case "overview": p.innerHTML = overviewShell(s); break;
    case "perf": p.innerHTML = `<div id="dyn"></div>`; break;
    case "console":
      p.innerHTML = `<div class="console">
        <pre id="logbox" class="log"></pre>
        <form id="cmdForm" class="cmd"><span>›</span>
          <input id="cmdIn" placeholder="Type a command, e.g. say Hello or time set day" autocomplete="off">
          <button class="btn primary small">Send</button></form></div>`;
      break;
    case "players":
      p.innerHTML = `<div class="card addrow">
          <input id="addName" placeholder="Player name" maxlength="16" autocomplete="off">
          <button class="btn small" data-do="pladd" data-pact="whitelist_add">Add to whitelist</button>
          <button class="btn small" data-do="pladd" data-pact="op">Make operator</button>
        </div><div id="dyn"></div>`;
      break;
    case "mods":
      p.innerHTML = `<div class="card addrow">
          <button class="btn small primary" data-do="upload">Upload .jar…</button>
          <input type="file" id="fileIn" accept=".jar" hidden>
          <input id="modUrl" placeholder="…or paste a direct download link to a .jar" autocomplete="off">
          <button class="btn small" data-do="modurl">Add from link</button>
        </div>
        <p class="muted small note">After changing mods or plugins, restart the server to apply them.</p>
        <div id="dyn"></div>`;
      break;
    case "browse":
      p.innerHTML = `<form id="mrForm" class="card addrow">
          <input id="mrq" placeholder="Search ${mrKind(s)} on Modrinth…" value="${esc(S.mrq)}" autocomplete="off">
          <button class="btn small primary">Search</button>
        </form>
        <p class="muted small note">Only versions for Minecraft ${esc(s.version)} on ${esc(TYPES[s.type].name)} are offered. Required dependencies are installed automatically.</p>
        <div id="dyn"></div>`;
      loadBrowse(s);
      return;
    case "settings":
      p.innerHTML = `<div id="dyn"></div>`;
      buildSettings(s);
      return;
  }
  paint();
}

const mrKind = s => (s.type === "paper" || s.type === "purpur") ? "plugins" : "mods";

function overviewShell(s) {
  return `
    <div id="stats"></div>
    <div class="card">
      <h3>Server files</h3>
      <p class="muted small">Open this server's folder in File Explorer to access its world, mods, plugins, configs and other files.</p>
      <button class="btn small" data-do="openfolder">📁 Open server folder location</button>
    </div>
    <div class="card" id="conn"></div>
    <div class="card" id="onl"></div>
    <div class="card">
      <h3>Description</h3>
      <p class="muted small">Shown under the server name in MCManager. The in-game server-list text is the MOTD in Settings.</p>
      <form id="metaForm">
        <textarea name="description" maxlength="300" rows="3" placeholder="What's this server about?">${esc(s.description)}</textarea>
        <div class="actions"><button class="btn primary small">Save description</button></div>
      </form>
    </div>
    <div class="card">
      <h3>Logo</h3>
      <div class="copy">
        ${s.has_icon ? `<img class="logo-preview" src="${iconUrl(s)}" alt="">` : `<span class="logo-preview av ph">⛏</span>`}
        <div class="grow">
          <p class="muted small">Shown in the server list and header. PNG, 64×64 pixels. Other sizes are resized automatically if Pillow is installed.</p>
          <button class="btn small" data-do="icon">Upload logo…</button>
          ${s.has_icon ? '<button class="btn small bad ghost" data-do="iconrm">Remove logo</button>' : ""}
        </div>
      </div>
    </div>
    <div class="card danger-zone">
      <h3>Remove from MCManager</h3>
      <p class="muted small">Removes this server from the list. Your files are kept.</p>
      <button class="btn small bad" data-do="remove">Remove from list</button>
    </div>`;
}

function paintOverview(s) {
  if (!$("#stats")) return;
  $("#stats").innerHTML = `<div class="stats">
    <div class="stat"><small>Status</small><b class="${s.status}">${statusLabel(s.status)}</b></div>
    <div class="stat"><small>Players online</small><b>${s.online}</b></div>
    <div class="stat"><small>Version</small><b>${esc(s.version)}</b></div>
    <div class="stat"><small>Needs Java</small><b>Java ${s.required_java}+</b></div>
  </div>`;
  $("#conn").innerHTML = `<h3>Connect</h3>
    <p class="muted small">In Minecraft, go to Multiplayer → Add Server and enter:</p>
    <div class="copy"><code>localhost:${s.port}</code><button class="btn small" data-do="copy">Copy address</button></div>
    <p class="muted small">Friends on your network can use your computer's local IP. To play over the internet, forward port ${s.port} on your router.</p>`;
  $("#onl").innerHTML = `<div class="rowline">
      <div class="grow">
        <h3>Online mode</h3>
        <p class="muted small">${s.online_mode
          ? "On: only real Minecraft accounts can join. Recommended."
          : "Off: anyone can join with any username. Only use it on a network you trust."}</p>
      </div>
      <button class="switch ${s.online_mode ? "on" : ""}" data-do="online" title="Toggle online mode"></button>
    </div>
    <p class="muted small">Takes effect after a restart.</p>`;
}

function spark(values, max, color) {
  const W = 600, H = 120;
  if (values.length < 2) return `<svg class="chart" viewBox="0 0 ${W} ${H}" preserveAspectRatio="none"></svg>`;
  const step = W / (values.length - 1);
  const pts = values.map((v, i) => {
    const y = H - 4 - (Math.min(v, max) / max) * (H - 8);
    return `${(i * step).toFixed(1)},${y.toFixed(1)}`;
  }).join(" ");
  return `<svg class="chart" viewBox="0 0 ${W} ${H}" preserveAspectRatio="none">
    <polyline fill="none" stroke="${color}" stroke-width="2" vector-effect="non-scaling-stroke" points="${pts}"/></svg>`;
}

async function paintPerf(s) {
  const p = await api(`/api/servers/${s.id}/perf`);
  const dyn = $("#dyn");
  if (!dyn || S.tab !== "perf") return;
  const last = p.samples[p.samples.length - 1] || {};
  const cpu = last.cpu ?? null, ram = last.ram ?? null;
  let tps = "N/A";
  if (p.tps_supported) tps = p.tps ? p.tps[0].toFixed(1) : (p.running ? "…" : "—");
  dyn.innerHTML = `
    ${p.psutil ? "" : `<div class="card"><p class="muted small">CPU and memory graphs need the optional psutil package. Install it with <code>pip install psutil</code>, then restart MCManager.${p.tps_supported ? " TPS still works." : ""}</p></div>`}
    <div class="stats">
      <div class="stat"><small>CPU</small><b>${cpu == null ? "—" : cpu + "%"}</b></div>
      <div class="stat"><small>Memory</small><b>${ram == null ? "—" : ram + " MB"}</b><small>of ${p.allocated} MB allocated</small></div>
      <div class="stat"><small>TPS (Paper / Purpur)</small><b>${tps}</b></div>
      <div class="stat"><small>Uptime · players</small><b>${p.running ? fmtDur(p.uptime) : "—"} · ${p.players}</b></div>
    </div>
    <div class="card"><h3>CPU</h3><p class="muted small">Percent of the whole machine, last ~6 minutes</p>${spark(p.samples.map(x => x.cpu || 0), 100, "#4ade80")}</div>
    <div class="card"><h3>Memory</h3><p class="muted small">Megabytes in use, out of ${p.allocated} MB allocated</p>${spark(p.samples.map(x => x.ram || 0), p.allocated, "#60a5fa")}</div>`;
}

function fmtDur(sec) {
  const h = Math.floor(sec / 3600), m = Math.floor((sec % 3600) / 60), s = sec % 60;
  return h ? `${h}h ${String(m).padStart(2, "0")}m` : `${m}m ${String(s).padStart(2, "0")}s`;
}

async function paintConsole(s) {
  const d = await api(`/api/servers/${s.id}/logs`);
  const box = $("#logbox");
  if (!box) return;
  const near = box.scrollHeight - box.scrollTop - box.clientHeight < 60;
  const text = d.lines.length ? d.lines.join("\n") : "The console is empty. Start the server to see its output here.";
  if (box.textContent !== text) {
    box.textContent = text;
    if (near) box.scrollTop = box.scrollHeight;
  }
}

async function paintPlayers(s) {
  const list = await api(`/api/servers/${s.id}/players`);
  const dyn = $("#dyn");
  if (!dyn || S.tab !== "players") return;
  dyn.innerHTML = list.length ? `<div class="card"><table class="tbl">
    <thead><tr><th>Player</th><th>Status</th><th>Access</th><th></th></tr></thead>
    <tbody>${list.map(p => `
      <tr>
        <td><b>${esc(p.name)}</b><small class="muted block">${esc(p.uuid || "UUID not known yet")}</small></td>
        <td>${p.online ? '<span class="chip good">Online</span>' : '<span class="chip">Offline</span>'}</td>
        <td><div class="chips">
          ${p.op ? '<span class="chip warn">Operator</span>' : ""}
          ${p.whitelisted ? '<span class="chip good">Whitelisted</span>' : ""}
          ${p.banned ? '<span class="chip bad">Banned</span>' : ""}
        </div></td>
        <td class="acts">
          <button class="btn small" data-do="pl" data-pact="${p.op ? "deop" : "op"}" data-name="${esc(p.name)}">${p.op ? "Remove OP" : "Make OP"}</button>
          <button class="btn small" data-do="pl" data-pact="${p.whitelisted ? "whitelist_remove" : "whitelist_add"}" data-name="${esc(p.name)}">${p.whitelisted ? "Un-whitelist" : "Whitelist"}</button>
          <button class="btn small" data-do="pl" data-pact="${p.banned ? "pardon" : "ban"}" data-name="${esc(p.name)}">${p.banned ? "Unban" : "Ban"}</button>
          ${p.online ? `<button class="btn small bad" data-do="pl" data-pact="kick" data-name="${esc(p.name)}">Kick</button>` : ""}
        </td>
      </tr>`).join("")}
    </tbody></table></div>`
    : `<div class="empty">No players yet. Anyone who joins your server will appear here.</div>`;
}

async function paintMods(s) {
  const d = await api(`/api/servers/${s.id}/mods`);
  const dyn = $("#dyn");
  if (!dyn || S.tab !== "mods") return;
  if (!d.supported) {
    dyn.innerHTML = `<div class="empty">Vanilla servers can't run mods or plugins. Create a Paper, Purpur, Fabric or NeoForge server to use them.</div>`;
    return;
  }
  dyn.innerHTML = `<div class="card"><h3>${esc(d.label)} (${d.mods.length})</h3>${d.mods.length
    ? d.mods.map(m => `
      <div class="mod ${m.enabled ? "" : "off"}">
        <div class="grow"><b>${esc(m.display)}</b><small class="muted block">${esc(m.size)}${m.enabled ? "" : " · disabled"}</small></div>
        <button class="switch ${m.enabled ? "on" : ""}" data-do="mod" data-mact="toggle" data-name="${esc(m.file)}" title="${m.enabled ? "Disable" : "Enable"}"></button>
        <button class="btn small bad ghost" data-do="mod" data-mact="delete" data-name="${esc(m.file)}">Delete</button>
      </div>`).join("")
    : `<p class="muted">No ${esc(d.label.toLowerCase())} installed yet. Browse Modrinth or upload a .jar above.</p>`}</div>`;
}

async function loadBrowse(s) {
  const dyn = $("#dyn");
  if (dyn) dyn.innerHTML = `<p class="muted">Searching Modrinth…</p>`;
  try {
    const d = await api(`/api/servers/${s.id}/modrinth?q=${encodeURIComponent(S.mrq)}`);
    if (S.tab !== "browse" || !$("#dyn")) return;
    $("#dyn").innerHTML = `<div class="card">${d.hits.length ? d.hits.map(h => `
      <div class="hit">
        ${h.icon_url ? `<img src="${esc(h.icon_url)}" alt="" onerror="this.style.visibility='hidden'">` : `<span class="av ph">⛏</span>`}
        <div class="grow">
          <b>${esc(h.title)}</b> <small class="muted">by ${esc(h.author)} · ${fmtNum(h.downloads)} downloads</small>
          <p class="muted small">${esc(h.description)}</p>
        </div>
        ${h.installed
          ? '<span class="chip good">Installed</span>'
          : `<button class="btn primary small" data-do="mrinstall" data-pid="${esc(h.project_id)}" data-title="${esc(h.title)}">Install</button>`}
      </div>`).join("") : `<div class="empty">Nothing found. Try another search.</div>`}</div>`;
  } catch (err) {
    if ($("#dyn")) $("#dyn").innerHTML = `<div class="empty">${esc(err.message)}</div>`;
  }
}

async function buildSettings(s) {
  const d = await api(`/api/servers/${s.id}/settings`);
  const dyn = $("#dyn");
  if (!dyn) return;
  dyn.innerHTML = `<form id="setForm" class="card">
    <div class="row">
      <div><label>Memory</label><select name="ram">${RAMS.map(([v, l]) => `<option value="${v}" ${v == d.ram ? "selected" : ""}>${l}</option>`).join("")}</select></div>
      <div><label>Online mode</label><select name="online-mode">
        <option value="true" ${d.properties["online-mode"] !== "false" ? "selected" : ""}>On (real Minecraft accounts)</option>
        <option value="false" ${d.properties["online-mode"] === "false" ? "selected" : ""}>Off (offline / cracked)</option>
      </select></div>
    </div>
    <div class="row">${FIELDS.map(([k, l, opt]) => `<div><label>${l}</label>${
      Array.isArray(opt)
        ? `<select name="${k}">${opt.map(o => `<option ${d.properties[k] === o ? "selected" : ""}>${o}</option>`).join("")}</select>`
        : `<input name="${k}" type="${opt === "number" ? "number" : "text"}" value="${esc(d.properties[k] ?? "")}">`
    }</div>`).join("")}</div>
    <p class="muted small">Changes take effect after a restart.</p>
    <div class="actions"><button class="btn primary">Save settings</button></div>
  </form>`;
}

/* ---------- polling ---------- */
async function loadServers() {
  S.servers = await api("/api/servers");
  if (!S.servers.find(s => s.id === S.id)) S.id = S.servers[0]?.id || null;
  renderList();
  renderMain();
}

async function paint() {
  const s = current();
  if (!s) return;
  try {
    if (S.tab === "overview") return paintOverview(s);
    if (S.tab === "perf") return await paintPerf(s);
    if (S.tab === "console") return await paintConsole(s);
    if (S.tab === "players") return await paintPlayers(s);
    if (S.tab === "mods") return await paintMods(s);
  } catch (e) { /* transient; next tick retries */ }
}

async function tick() {
  try {
    S.servers = await api("/api/servers");
    renderList();
    const s = current();
    if (!s) {
      if (S.servers.length) { S.id = S.servers[0].id; renderList(); renderMain(); }
      return;
    }
    if (s.status !== S.lastStatus) {
      if (s.status === "running" && window.SFX) SFX.levelUp();
      return renderMain();
    }
    await paint();
  } catch (e) { /* offline or busy; try again next tick */ }
}

/* ---------- new server dialog ---------- */
function openNew() {
  $("#modalCard").innerHTML = `
    <div class="mhead"><h2>Create a server</h2><button class="x" data-do="closeModal" aria-label="Close">✕</button></div>
    <label>Server name</label>
    <input id="f-name" value="My Server" maxlength="40">
    <label>Server type</label>
    <div class="types">${Object.entries(TYPES).map(([k, t]) => `
      <button class="type" data-do="pickType" data-type="${k}">
        <b>${t.name} ${t.rec ? '<span class="chip good">Recommended</span>' : ""}</b>
        <small>${t.desc}</small>
      </button>`).join("")}</div>
    <div class="row">
      <div><label>Minecraft version</label><select id="f-version"></select></div>
      <div><label>Memory</label><select id="f-ram">${RAMS.map(([v, l]) => `<option value="${v}" ${v == 4096 ? "selected" : ""}>${l}</option>`).join("")}</select></div>
    </div>
    <div class="row">
      <div><label>Port</label><input id="f-port" type="number" value="25565"></div>
      <div></div>
    </div>
    <label class="check"><input type="checkbox" id="f-eula"> I agree to the <a href="https://aka.ms/MinecraftEULA" target="_blank" rel="noopener">Minecraft EULA</a></label>
    <div id="mprog" hidden>
      <p id="mmsg" class="muted small"></p>
      <div class="progress"><div id="mbar"></div></div>
    </div>
    <div class="actions">
      <button class="btn ghost" data-do="closeModal">Cancel</button>
      <button class="btn primary" id="f-create" data-do="create">Create server</button>
    </div>`;
  $("#modal").hidden = false;
  pickType("paper");
}

function pickType(t) {
  S.form.type = t;
  document.querySelectorAll(".type").forEach(b => b.classList.toggle("on", b.dataset.type === t));
  loadVersions(t);
}

async function loadVersions(type) {
  const sel = $("#f-version");
  sel.disabled = true;
  sel.innerHTML = `<option>Loading…</option>`;
  try {
    if (!S.versions[type]) S.versions[type] = (await api(`/api/versions?type=${type}`)).versions;
    sel.innerHTML = S.versions[type].map(v => `<option>${esc(v)}</option>`).join("");
    sel.disabled = false;
  } catch (e) {
    sel.innerHTML = `<option>Unavailable</option>`;
    toast(e.message, true);
  }
}

async function createServer() {
  const body = {
    name: $("#f-name").value.trim(),
    type: S.form.type,
    version: $("#f-version").value,
    ram: +$("#f-ram").value,
    port: +$("#f-port").value,
    eula: $("#f-eula").checked
  };
  if (!body.eula) return toast("Please accept the Minecraft EULA first.", true);
  const btn = $("#f-create");
  btn.disabled = true;
  $("#mprog").hidden = false;
  try {
    const {id} = await api("/api/servers", "POST", body);
    await pollJob(id);
    $("#modal").hidden = true;
    toast("Server created!");
    S.id = id;
    await loadServers();
  } catch (e) {
    toast(e.message, true);
    $("#mmsg").textContent = e.message;
    btn.disabled = false;
  }
}

async function pollJob(id) {
  while (true) {
    const j = await api(`/api/jobs/${id}`);
    $("#mbar").style.width = Math.round(j.progress * 100) + "%";
    $("#mmsg").textContent = j.message;
    if (j.status === "done") return j;
    if (j.status === "error") throw new Error(j.message);
    await new Promise(r => setTimeout(r, 800));
  }
}

/* ---------- install from pack (offline) ---------- */
async function openPacks() {
  S.pickedPack = "";
  $("#modalCard").innerHTML = `
    <div class="mhead"><h2>Install from a pack</h2><button class="x" data-do="closeModal" aria-label="Close">✕</button></div>
    <p class="muted small">Packs are complete servers that install without an internet connection.</p>
    <div id="packList"><p class="muted">Looking for packs…</p></div>
    <label>Or paste the full path to a pack .zip</label>
    <input id="packPath" placeholder="C:\\Users\\you\\Desktop\\my-server.zip" autocomplete="off">
    <div class="card" style="margin-top:12px">
      <b>Import a Modrinth modpack</b>
      <p class="muted small">Select a .mrpack file. MCManager creates the matching Fabric or NeoForge server, downloads required server mods, and applies shared and server overrides. Client-only and optional files are skipped.</p>
      <input id="mrpackFile" type="file" accept=".mrpack,application/zip">
      <button class="btn small" data-do="importMrpack" style="margin-top:8px">Import .mrpack</button>
    </div>
    <div class="row">
      <div><label>Server name</label><input id="p-name" maxlength="40" placeholder="Leave empty to use the pack's name"></div>
      <div><label>Port</label><input id="p-port" type="number" value="25565"></div>
    </div>
    <label class="check"><input type="checkbox" id="p-eula"> I agree to the <a href="https://aka.ms/MinecraftEULA" target="_blank" rel="noopener">Minecraft EULA</a></label>
    <div id="mprog" hidden><p id="mmsg" class="muted small"></p><div class="progress"><div id="mbar"></div></div></div>
    <div class="actions">
      <button class="btn ghost" data-do="closeModal">Cancel</button>
      <button class="btn primary" id="p-install" data-do="installPack">Install pack</button>
    </div>`;
  $("#modal").hidden = false;
  try {
    const d = await api("/api/packs");
    $("#packList").innerHTML = d.packs.length ? d.packs.map(p => `
      <button class="pack" data-do="pickPack" data-path="${esc(p.path)}">
        <span class="av ph">📦</span>
        <span class="grow"><b>${esc(p.name)}</b> <small class="muted">${esc(p.type)} ${esc(p.version)} · ${esc(p.size)}</small>
          ${p.description ? `<small class="muted block">${esc(p.description)}</small>` : ""}</span>
      </button>`).join("")
      : `<div class="empty">No packs found yet.<br>Put pack .zip files in one of these folders, then reopen this window:<br><code>${d.folders.map(esc).join("<br>")}</code></div>`;
  } catch (err) {
    $("#packList").innerHTML = `<div class="empty">${esc(err.message)}</div>`;
  }
}

async function importMrpack() {
  const file = $("#mrpackFile").files[0];
  if (!file) return toast("Choose a .mrpack file first", true);
  if (!$("#p-eula").checked) return toast("Please accept the Minecraft EULA first.", true);
  const button = document.querySelector('[data-do="importMrpack"]');
  button.disabled = true;
  $("#mprog").hidden = false;
  $("#mmsg").textContent = "Uploading modpack…";
  try {
    const params = new URLSearchParams({filename: file.name, name: $("#p-name").value.trim(),
      port: $("#p-port").value || "25565", eula: "1"});
    const response = await fetch(`/api/packs/import-mrpack?${params}`, {method: "POST", body: file});
    const data = await response.json().catch(() => ({}));
    if (!response.ok) throw new Error(data.error || `Upload failed (${response.status})`);
    await pollJob(data.id);
    const result = await api(`/api/jobs/${data.id}`);
    if (result.status === "error") throw new Error(result.message);
    $("#modal").hidden = true;
    toast("Modrinth modpack imported!");
    S.id = data.id;
    await loadServers();
  } catch (err) {
    toast(err.message, true);
    $("#mmsg").textContent = err.message;
    button.disabled = false;
  }
}

async function installPack() {
  const path = $("#packPath").value.trim() || S.pickedPack;
  if (!path) return toast("Pick a pack first", true);
  if (!$("#p-eula").checked) return toast("Please accept the Minecraft EULA first.", true);
  $("#p-install").disabled = true;
  $("#mprog").hidden = false;
  try {
    const {id} = await api("/api/packs/import", "POST", {
      path, name: $("#p-name").value.trim(), port: +$("#p-port").value, eula: true
    });
    await pollJob(id);
    $("#modal").hidden = true;
    toast("Server imported!");
    S.id = id;
    await loadServers();
  } catch (err) {
    toast(err.message, true);
    $("#mmsg").textContent = err.message;
    $("#p-install").disabled = false;
  }
}

/* ---------- events ---------- */
document.addEventListener("click", async e => {
  const srv = e.target.closest("[data-id]");
  if (srv) return select(srv.dataset.id);
  const tab = e.target.closest("[data-tab]");
  if (tab) { S.tab = tab.dataset.tab; return renderMain(); }
  const el = e.target.closest("[data-do]");
  if (!el) return;
  const s = current();
  const d = el.dataset.do;
  try {
    if (d === "newserver") return openNew();
    if (d === "closeModal") { $("#modal").hidden = true; return; }
    if (d === "pickType") return pickType(el.dataset.type);
    if (d === "create") return createServer();
    if (d === "act") {
      const r = await api(`/api/servers/${s.id}/action`, "POST", {action: el.dataset.act});
      toast({start: "Starting server…", stop: "Stopping server…", restart: "Restarting…", kill: "Server stopped"}[el.dataset.act]);
      S.servers = S.servers.map(x => x.id === r.id ? r : x);
      return renderMain();
    }
    if (d === "openfolder") {
      await api(`/api/servers/${s.id}/open-folder`, "POST");
      return toast("Opened server folder");
    }
    if (d === "copy") {
      await navigator.clipboard.writeText(`localhost:${s.port}`);
      return toast("Address copied");
    }
    if (d === "online") {
      if (s.online_mode && !confirm("Offline mode lets players join with ANY username, including names that belong to other people. Only use it on a network you trust. Turn it off anyway?")) return;
      const r = await api(`/api/servers/${s.id}/online`, "POST", {enabled: !s.online_mode});
      toast(r.note);
      return loadServers();
    }
    if (d === "icon") return $("#iconIn").click();
    if (d === "iconrm") {
      await api(`/api/servers/${s.id}/icon`, "DELETE");
      toast("Logo removed");
      return loadServers();
    }
    if (d === "packs") return openPacks();
    if (d === "pickPack") {
      S.pickedPack = el.dataset.path;
      $("#packPath").value = "";
      document.querySelectorAll(".pack").forEach(b => b.classList.toggle("on", b === el));
      return;
    }
    if (d === "installPack") return installPack();
    if (d === "importMrpack") return importMrpack();
    if (d === "remove") {
      if (!confirm(`Remove "${s.name}" from MCManager? Your files will be kept.`)) return;
      await api(`/api/servers/${s.id}`, "DELETE");
      S.id = null;
      toast("Removed from list");
      return loadServers();
    }
    if (d === "pl") {
      const r = await api(`/api/servers/${s.id}/players`, "POST", {action: el.dataset.pact, name: el.dataset.name});
      toast(r.message);
      return paint();
    }
    if (d === "pladd") {
      const name = $("#addName").value.trim();
      if (!name) return toast("Type a player name first", true);
      const r = await api(`/api/servers/${s.id}/players`, "POST", {action: el.dataset.pact, name});
      $("#addName").value = "";
      toast(r.message);
      return paint();
    }
    if (d === "upload") return $("#fileIn").click();
    if (d === "modurl") {
      const url = $("#modUrl").value.trim();
      if (!url) return toast("Paste a link first", true);
      toast("Downloading…");
      await api(`/api/servers/${s.id}/mods`, "POST", {action: "url", url});
      $("#modUrl").value = "";
      toast("Added. Restart the server to use it.");
      return paint();
    }
    if (d === "mod") {
      await api(`/api/servers/${s.id}/mods`, "POST", {action: el.dataset.mact, name: el.dataset.name});
      toast(el.dataset.mact === "delete" ? "Deleted" : "Updated. Restart the server to apply.");
      return paint();
    }
    if (d === "mrinstall") {
      el.disabled = true;
      el.textContent = "Installing…";
      try {
        const r = await api(`/api/servers/${s.id}/modrinth/install`, "POST",
          {project_id: el.dataset.pid, title: el.dataset.title});
        toast(r.message + (r.message.startsWith("Installed") ? " Restart the server to load it." : ""));
        return loadBrowse(s);
      } catch (err) {
        toast(err.message, true);
        el.disabled = false;
        el.textContent = "Install";
        return;
      }
    }
  } catch (err) {
    toast(err.message, true);
  }
});

document.addEventListener("change", async e => {
  const s = current();
  if (!s || !e.target.files || !e.target.files[0]) return;
  const f = e.target.files[0];
  if (e.target.id === "iconIn") {
    try {
      const r = await fetch(`/api/servers/${s.id}/icon`, {method: "POST", body: f});
      const d = await r.json();
      if (!r.ok) throw new Error(d.error || "Upload failed");
      toast("Logo updated");
      await loadServers();
    } catch (err) {
      toast(err.message, true);
    } finally {
      e.target.value = "";
    }
    return;
  }
  if (e.target.id === "fileIn") {
    try {
      toast(`Uploading ${f.name}…`);
      const r = await fetch(`/api/servers/${s.id}/mods/upload?name=${encodeURIComponent(f.name)}`,
        {method: "POST", body: f});
      const d = await r.json();
      if (!r.ok) throw new Error(d.error || "Upload failed");
      toast("Uploaded. Restart the server to use it.");
      paint();
    } catch (err) {
      toast(err.message, true);
    } finally {
      e.target.value = "";
    }
  }
});

document.addEventListener("submit", async e => {
  e.preventDefault();
  const f = e.target;
  const s = current();
  if (!s) return;
  try {
    if (f.id === "cmdForm") {
      const v = $("#cmdIn").value.trim();
      if (!v) return;
      await api(`/api/servers/${s.id}/command`, "POST", {command: v});
      $("#cmdIn").value = "";
      paintConsole(s);
    } else if (f.id === "setForm") {
      const body = Object.fromEntries(new FormData(f).entries());
      body.ram = +body.ram;
      const r = await api(`/api/servers/${s.id}/settings`, "POST", body);
      toast(r.note);
      loadServers();
    } else if (f.id === "metaForm") {
      const description = f.elements.description.value;
      await api(`/api/servers/${s.id}/meta`, "POST", {description});
      toast("Description saved");
      loadServers();
    } else if (f.id === "mrForm") {
      S.mrq = $("#mrq").value.trim();
      loadBrowse(s);
    }
  } catch (err) {
    toast(err.message, true);
  }
});

async function init() {
  try {
    const sys = await api("/api/system");
    $("#sys").innerHTML = sys.java
      ? `<span class="dot running"></span> Java ${sys.java} detected`
      : `<span class="dot warnd"></span> Java not found. <a href="https://adoptium.net" target="_blank" rel="noopener">Install Java</a>`;
  } catch (e) { /* ignore */ }
  await loadServers();
  setInterval(tick, 1500);
}
init();

// Warn before leaving while servers are active. pagehide fires only after the
// user accepts the browser's confirmation, so cancelling the dialog won't stop them.
let shutdownBeaconSent = false;
function hasActiveServers() {
  return S.servers.some(s => s.status === "running" || s.status === "starting");
}
window.addEventListener("beforeunload", event => {
  if (!hasActiveServers()) return;
  event.preventDefault();
  event.returnValue = "Minecraft servers are still running. Close MCManager and stop them first?";
});
window.addEventListener("pagehide", () => {
  if (!shutdownBeaconSent && hasActiveServers()) {
    shutdownBeaconSent = true;
    try { navigator.sendBeacon("/api/shutdown", new Blob(["{}"], {type: "application/json"})); }
    catch (e) { fetch("/api/shutdown", {method: "POST", keepalive: true}).catch(() => {}); }
  }
});
</script>
<script>
/* Sound effects are synthesized in the browser (no game audio is used). */
(function () {
  let ctx = null, on = true;
  try { on = localStorage.getItem("mc-sound") !== "off"; } catch (e) {}
  function audio() {
    if (!ctx) {
      const C = window.AudioContext || window.webkitAudioContext;
      if (!C) return null;
      ctx = new C();
    }
    if (ctx.state === "suspended") ctx.resume();
    return ctx;
  }
  function note(freq, dur, o = {}) {
    if (!on) return;
    const a = audio();
    if (!a) return;
    const t = a.currentTime + (o.delay || 0);
    const osc = a.createOscillator(), g = a.createGain();
    osc.type = o.type || "triangle";
    osc.frequency.setValueAtTime(freq, t);
    if (o.slide) osc.frequency.exponentialRampToValueAtTime(Math.max(40, freq * o.slide), t + dur);
    g.gain.setValueAtTime(0.0001, t);
    g.gain.exponentialRampToValueAtTime(o.vol || 0.1, t + 0.01);
    g.gain.exponentialRampToValueAtTime(0.0001, t + dur);
    osc.connect(g).connect(a.destination);
    osc.start(t);
    osc.stop(t + dur + 0.02);
  }
  window.SFX = {
    click() { note(660, 0.07, {type: "square", vol: 0.05, slide: 0.6}); },
    hover() { note(1200, 0.03, {type: "triangle", vol: 0.02}); },
    ping() { note(880, 0.12, {type: "triangle", vol: 0.08}); },
    success() { note(523, 0.14, {vol: 0.1}); note(784, 0.22, {vol: 0.1, delay: 0.12}); },
    levelUp() { [523, 659, 784, 1047].forEach((f, i) => note(f, 0.18, {type: "square", vol: 0.06, delay: i * 0.1})); },
    error() { note(220, 0.25, {type: "sawtooth", vol: 0.06, slide: 0.7}); }
  };

  document.addEventListener("click", e => {
    if (e.target.closest("button, .srv, .switch, .tabs button, .pack, .type")) SFX.click();
  }, true);

  let lastHover = null;
  document.addEventListener("mouseover", e => {
    const el = e.target.closest("button, .srv, .tabs button");
    if (el && el !== lastHover) { lastHover = el; SFX.hover(); }
  }, true);

  const btn = document.createElement("button");
  btn.className = "sound-toggle";
  btn.title = "Turn sound effects on or off";
  const paint = () => { btn.textContent = on ? "♪ ON" : "♪ OFF"; };
  btn.addEventListener("click", () => {
    on = !on;
    try { localStorage.setItem("mc-sound", on ? "on" : "off"); } catch (e) {}
    paint();
    if (on) SFX.ping();
  });
  paint();
  document.body.appendChild(btn);
})();
</script>
</body>
</html>
'''


# ----------------------------------------------------------------------------
# Entry point
# ----------------------------------------------------------------------------
def shutdown_all():
    for sid in list(RUN):
        if status(sid) != "stopped":
            try:
                stop_server(sid)
                wait_stopped(sid, timeout=90)
            except Exception:
                pass


def log(msg):
    if sys.stdout is not None:  # windowed builds have no console
        print(msg)


def main():
    threading.Thread(target=sampler, daemon=True).start()
    server = ThreadingHTTPServer((HOST, 0), Handler)  # port 0: the OS picks a free port
    url = f"http://{HOST}:{server.server_address[1]}"
    threading.Thread(target=server.serve_forever, daemon=True).start()

    if webview is not None:
        webview.create_window("MCManager", url, width=1180, height=780, min_size=(720, 560))
        webview.start()  # blocks until the window is closed
        log("Window closed. Stopping running servers safely…")
        shutdown_all()
        server.shutdown()
    else:
        log(f"MCManager is running at {url}")
        log("Tip: pip install pywebview to run MCManager as a native window.")
        threading.Timer(1.0, lambda: webbrowser.open(url)).start()
        try:
            while True:
                time.sleep(3600)
        except KeyboardInterrupt:
            log("Stopping servers…")
            shutdown_all()


if __name__ == "__main__":
    import atexit
    atexit.register(shutdown_all)
    main()
