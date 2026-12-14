#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
Моя волна для SoundCloud: приложение-плеер.

Запуск:  python sc_wave.py   (или двойной клик по файлу)
При первом запуске на рабочем столе сам появится ярлык «Моя волна»:
дальше запускай приложение им, консоль больше не нужна.

Нужен только Python 3 и браузер Edge или Chrome. Ничего ставить не надо.
Токен, настройки и лайки хранятся в %APPDATA%\\SCWave и не зависят от того,
откуда запущен файл.
"""
import base64
import ctypes
import json
import math
import os
import random
import re
import secrets
import shutil
import struct
import subprocess
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import webbrowser
import zlib
from concurrent.futures import ThreadPoolExecutor
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from ctypes import wintypes
from pathlib import Path

APP_DIR = Path(__file__).resolve().parent


def _data_dir():
    base = os.environ.get("APPDATA")
    d = (Path(base) / "SCWave") if base else (Path.home() / ".sc_wave")
    try:
        d.mkdir(parents=True, exist_ok=True)
        return d
    except Exception:
        return APP_DIR


DATA = _data_dir()
CFG = DATA / "sc_tool_config.json"
PREFS = DATA / "sc_wave_prefs.json"
BGFILE = DATA / "sc_wave_bg.json"
LIKES = DATA / "sc_wave_likes.json"
STATE = DATA / "sc_wave_state.json"
ICON = DATA / "sc_wave.ico"
PROFILE = DATA / "browser_profile"
PORTS = range(8765, 8776)
API = "https://api-v2.soundcloud.com"
WAVE_SIZE = 40
SEEDS = 20
IDLE_EXIT = 120          # сек без сигнала от окна -> сервер выключается

KEY = secrets.token_hex(16)
PORT = 0
LAST_PING = 0.0
LIKE_LOCK = threading.Lock()
PREF_LOCK = threading.Lock()
TITLE = {"v": "Моя волна"}           # текущий заголовок окна (его присылает страница)
GEO = {"ready": False}               # окно уже восстановлено, можно сохранять его положение
SYNC = {"ok": True, "note": ""}
HWND = 0
DRAG = {}
RSZ = {}
SHORT = {"res": "", "err": ""}      # результат создания ярлыка: "", created, exists, fail, na

NOISE = (r"remix|rmx|edit|bootleg|flip|vip|mashup|mash-up|rework|refix|cover|version|"
         r"remaster(?:ed)?|slowed|sped ?up|speed ?up|reverb|nightcore|extended|radio|"
         r"instrumental|acoustic|live|mix|remake")


def read_json(p, default):
    try:
        return json.loads(p.read_text(encoding="utf-8"))
    except Exception:
        return default


def write_json(p, d):
    """Атомарная запись: сначала во временный файл, потом подмена. Настройки не битятся при закрытии."""
    tmp = p.with_name(p.name + ".tmp")
    tmp.write_text(json.dumps(d, ensure_ascii=False, indent=1), encoding="utf-8")
    os.replace(tmp, p)


def migrate_old_files():
    """Один раз подтягиваем данные, которые раньше лежали рядом со скриптом."""
    if DATA == APP_DIR or read_json(STATE, {}).get("migrated"):
        return
    for n in ("sc_tool_config.json", "sc_wave_prefs.json", "sc_wave_bg.json", "sc_wave_likes.json"):
        old, new = APP_DIR / n, DATA / n
        try:
            if old.exists() and not new.exists():
                shutil.copy2(old, new)
        except Exception:
            pass
    st = read_json(STATE, {})
    st["migrated"] = True
    write_json(STATE, st)


# ---------- ярлык на рабочем столе ----------
def make_icon(path):
    S = 128
    c = (S - 1) / 2
    R = S * 0.46
    raw = bytearray()
    for y in range(S):
        raw.append(0)
        for x in range(S):
            d = math.hypot(x - c, y - c)
            a = max(0.0, min(1.0, R - d + 0.5))
            if a <= 0:
                raw += b"\0\0\0\0"
                continue
            t = (x + y) / (2 * S)
            r, g, b = 180 + 75 * t, 76 - 15 * t, 255 - 101 * t
            hl = max(0.0, 1 - math.hypot(x - S * .35, y - S * .28) / (S * .32))
            r, g, b = r + (255 - r) * hl * .55, g + (255 - g) * hl * .55, b + (255 - b) * hl * .55
            wy = S * .55 + math.sin(x / S * math.pi * 3) * S * .07
            if abs(y - wy) < S * .035 and d < R * .78:
                r = g = b = 255
            raw += bytes((int(r), int(g), int(b), int(a * 255)))

    def chunk(tag, body):
        return (struct.pack(">I", len(body)) + tag + body +
                struct.pack(">I", zlib.crc32(tag + body) & 0xffffffff))

    png = (b"\x89PNG\r\n\x1a\n" + chunk(b"IHDR", struct.pack(">IIBBBBB", S, S, 8, 6, 0, 0, 0)) +
           chunk(b"IDAT", zlib.compress(bytes(raw), 9)) + chunk(b"IEND", b""))
    ico = struct.pack("<HHH", 0, 1, 1) + struct.pack("<BBBBHHII", S, S, 0, 0, 1, 32, len(png), 22) + png
    path.write_bytes(ico)


def _special_dir(csidl):
    buf = ctypes.create_unicode_buffer(260)
    ctypes.windll.shell32.SHGetFolderPathW(None, csidl, None, 0, buf)
    return buf.value


def _run_quiet(cmd, env=None):
    r = subprocess.run(cmd, capture_output=True, stdin=subprocess.DEVNULL, timeout=40,
                       creationflags=0x08000000, env=env)
    out = (r.stderr or r.stdout or b"").decode("utf-8", "replace").strip()
    return r.returncode, out


def _make_lnk(lnk, target, args, wd, icon):
    """Создаём .lnk двумя способами: через VBScript, если не вышло - через PowerShell."""
    errs = []
    sysroot = Path(os.environ.get("SystemRoot", r"C:\Windows"))

    def q(x):
        return '"' + x.replace('"', '""') + '"'
    try:
        vbs = DATA / "mk_shortcut.vbs"
        vbs.write_text("\n".join([
            'Set s = CreateObject("WScript.Shell").CreateShortcut(%s)' % q(lnk),
            "s.TargetPath = %s" % q(target), "s.Arguments = %s" % q(args),
            "s.WorkingDirectory = %s" % q(wd), "s.IconLocation = %s" % q(icon),
            "s.Description = %s" % q("Моя волна для SoundCloud"), "s.Save"]) + "\n", encoding="utf-16")
        code, out = _run_quiet([str(sysroot / "System32" / "cscript.exe"), "//nologo", str(vbs)])
        if code == 0 and Path(lnk).exists():
            return True, ""
        errs.append("vbs: " + out)
    except Exception as e:
        errs.append("vbs: " + str(e))
    try:
        ps = ('$s=(New-Object -ComObject WScript.Shell).CreateShortcut($env:SCW_L);'
              '$s.TargetPath=$env:SCW_T;$s.Arguments=$env:SCW_A;$s.WorkingDirectory=$env:SCW_W;'
              '$s.IconLocation=$env:SCW_I;$s.Save()')
        enc = base64.b64encode(ps.encode("utf-16-le")).decode()
        env = dict(os.environ, SCW_L=lnk, SCW_T=target, SCW_A=args, SCW_W=wd, SCW_I=icon)
        exe = sysroot / "System32" / "WindowsPowerShell" / "v1.0" / "powershell.exe"
        code, out = _run_quiet([str(exe), "-NoProfile", "-NonInteractive", "-ExecutionPolicy", "Bypass",
                                "-EncodedCommand", enc], env)
        if code == 0 and Path(lnk).exists():
            return True, ""
        errs.append("ps: " + out)
    except Exception as e:
        errs.append("ps: " + str(e))
    return False, " | ".join(errs)


def ensure_shortcut(force=False):
    """Ярлык на рабочем столе и в меню Пуск."""
    if os.name != "nt":
        return "na"
    me = str(Path(__file__).resolve())
    st = read_json(STATE, {})
    if not force and st.get("sc3") == me:
        return "exists"
    SHORT["err"] = ""
    try:
        if not ICON.exists():
            make_icon(ICON)
        exe = Path(sys.executable)
        w = exe.with_name("pythonw.exe")
        target = w if w.exists() else exe
        made, errs = [], []
        for d in (_special_dir(0x10), _special_dir(0x02), str(APP_DIR)):   # стол, Пуск, папка скрипта
            if not d:
                continue
            lnk = str(Path(d) / "Моя волна.lnk")
            ok, err = _make_lnk(lnk, str(target), '"%s"' % me, str(APP_DIR), str(ICON) + ",0")
            (made if ok else errs).append(lnk if ok else err)
        if made:
            st["sc3"] = me
            write_json(STATE, st)
            return "created"
        SHORT["err"] = " | ".join(errs)[:300] or "файл ярлыка не появился"
        return "fail"
    except Exception as e:
        SHORT["err"] = str(e)[:300]
        return "fail"


def lnk_paths():
    out = []
    if os.name != "nt":
        return out
    for d in (_special_dir(0x10), _special_dir(0x02), str(APP_DIR)):
        try:
            p = Path(d) / "Моя волна.lnk"
            if d and p.exists():
                out.append(str(p))
        except Exception:
            pass
    return out


def shortcut_job():
    SHORT["res"] = ensure_shortcut()


# ---------- управление окном (Windows) ----------
_WIN_READY = False


def _win_api():
    global _WIN_READY
    u, g, W = ctypes.windll.user32, ctypes.windll.gdi32, wintypes
    if not _WIN_READY:
        u.IsWindow.argtypes = [W.HWND]
        u.IsWindowVisible.argtypes = [W.HWND]
        u.GetClassNameW.argtypes = [W.HWND, W.LPWSTR, ctypes.c_int]
        u.GetWindowTextW.argtypes = [W.HWND, W.LPWSTR, ctypes.c_int]
        u.ShowWindow.argtypes = [W.HWND, ctypes.c_int]
        u.IsZoomed.argtypes = [W.HWND]
        u.PostMessageW.argtypes = [W.HWND, W.UINT, W.WPARAM, W.LPARAM]
        u.GetWindowRect.argtypes = [W.HWND, ctypes.POINTER(W.RECT)]
        u.SetWindowRgn.argtypes = [W.HWND, W.HRGN, W.BOOL]
        u.GetWindowLongW.argtypes = [W.HWND, ctypes.c_int]
        u.GetWindowLongW.restype = ctypes.c_long
        u.SetWindowLongW.argtypes = [W.HWND, ctypes.c_int, ctypes.c_long]
        u.SetLayeredWindowAttributes.argtypes = [W.HWND, W.DWORD, ctypes.c_ubyte, W.DWORD]
        g.CreateRectRgn.argtypes = [ctypes.c_int] * 4
        g.CreateRectRgn.restype = W.HRGN
        g.CreateRoundRectRgn.argtypes = [ctypes.c_int] * 6
        g.CreateRoundRectRgn.restype = W.HRGN
        g.CombineRgn.argtypes = [W.HRGN, W.HRGN, W.HRGN, ctypes.c_int]
        g.DeleteObject.argtypes = [W.HANDLE]
        u.SetWindowPos.argtypes = [W.HWND, W.HWND, ctypes.c_int, ctypes.c_int, ctypes.c_int, ctypes.c_int, W.UINT]
        u.IsIconic.argtypes = [W.HWND]
        u.GetSystemMetrics.argtypes = [ctypes.c_int]
        _WIN_READY = True
    return u, g


def find_hwnd(title):
    global HWND
    u, _ = _win_api()
    if HWND and u.IsWindow(HWND):
        return HWND
    HWND = 0
    found = []
    proc_t = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    cls, buf = ctypes.create_unicode_buffer(64), ctypes.create_unicode_buffer(512)

    def cb(h, _):
        if u.IsWindowVisible(h):
            u.GetClassNameW(h, cls, 64)
            if cls.value == "Chrome_WidgetWin_1":
                u.GetWindowTextW(h, buf, 512)
                if buf.value == title:
                    found.append(h)
        return True
    u.EnumWindows(proc_t(cb), 0)
    HWND = found[0] if found else 0
    return HWND


def content_rect(h):
    """Где внутри окна лежит сама страница (без строки заголовка и невидимых рамок), в координатах экрана."""
    u, _ = _win_api()
    found = []
    proc_t = ctypes.WINFUNCTYPE(wintypes.BOOL, wintypes.HWND, wintypes.LPARAM)
    cls = ctypes.create_unicode_buffer(64)

    def cb(c, _):
        u.GetClassNameW(c, cls, 64)
        if cls.value == "Chrome_RenderWidgetHostHWND":
            rc = wintypes.RECT()
            if u.GetWindowRect(c, ctypes.byref(rc)) and rc.right - rc.left > 50 and rc.bottom - rc.top > 50:
                found.append(rc)
        return True
    u.EnumChildWindows.argtypes = [wintypes.HWND, proc_t, wintypes.LPARAM]
    u.EnumChildWindows(h, proc_t(cb), 0)
    if not found:
        return None
    return max(found, key=lambda r: (r.right - r.left) * (r.bottom - r.top))


def work_area(h):
    """Рабочая область (без панели задач) того монитора, где сейчас окно."""
    u, _ = _win_api()

    class MI(ctypes.Structure):
        _fields_ = [("cbSize", wintypes.DWORD), ("rcMonitor", wintypes.RECT),
                    ("rcWork", wintypes.RECT), ("dwFlags", wintypes.DWORD)]
    try:
        u.MonitorFromWindow.argtypes = [wintypes.HWND, wintypes.DWORD]
        u.MonitorFromWindow.restype = wintypes.HANDLE
        u.GetMonitorInfoW.argtypes = [wintypes.HANDLE, ctypes.POINTER(MI)]
        mon = u.MonitorFromWindow(h, 2)
        mi = MI()
        mi.cbSize = ctypes.sizeof(MI)
        if mon and u.GetMonitorInfoW(mon, ctypes.byref(mi)):
            return mi.rcWork
    except Exception:
        pass
    rc = wintypes.RECT()
    u.SystemParametersInfoW(0x0030, 0, ctypes.byref(rc), 0)
    return rc


def clamp_geo(g):
    """Не даём восстановить окно за пределами экранов."""
    u, _ = _win_api()
    vx, vy = u.GetSystemMetrics(76), u.GetSystemMetrics(77)
    vw, vh = u.GetSystemMetrics(78), u.GetSystemMetrics(79)
    w = max(320, min(int(g["w"]), vw))
    h = max(180, min(int(g["h"]), vh))
    x = max(vx - w + 140, min(int(g["x"]), vx + vw - 140))
    y = max(vy, min(int(g["y"]), vy + vh - 90))
    return x, y, w, h


def win_op(title, op, value):
    if os.name != "nt":
        return False
    u, g = _win_api()
    h = find_hwnd(title)
    if not h:
        return False
    if op == "min":
        u.ShowWindow(h, 6)
    elif op == "max":
        u.ShowWindow(h, 9 if u.IsZoomed(h) else 3)
    elif op == "close":
        u.PostMessageW(h, 0x0010, 0, 0)
    elif op == "top":
        u.SetWindowPos(h, -1 if value else -2, 0, 0, 0, 0, 0x0001 | 0x0002 | 0x0010)
    elif op == "opacity":
        a = max(30, min(100, int(value or 100)))
        ex = u.GetWindowLongW(h, -20)
        if a >= 100:
            u.SetWindowLongW(h, -20, ex & ~0x00080000)
        else:
            u.SetWindowLongW(h, -20, ex | 0x00080000)
            u.SetLayeredWindowAttributes(h, 0, int(255 * a / 100), 2)
    elif op == "place":
        v = value if isinstance(value, dict) else {}
        r = wintypes.RECT()
        u.GetWindowRect(h, ctypes.byref(r))
        w = max(320, int(v.get("w") or (r.right - r.left)))
        hh = max(180, int(v.get("h") or (r.bottom - r.top)))
        if u.IsZoomed(h):
            u.ShowWindow(h, 9)
        wa = work_area(h)
        w, hh = min(w, wa.right - wa.left), min(hh, wa.bottom - wa.top)
        if v.get("center"):
            x = wa.left + (wa.right - wa.left - w) // 2
            y = wa.top + (wa.bottom - wa.top - hh) // 2
        else:
            x, y = int(v.get("x", r.left)), int(v.get("y", r.top))
        u.SetWindowPos(h, None, x, y, w, hh, 0x0004 | 0x0010)
    elif op == "crop":
        v = value if isinstance(value, dict) else {}
        if not v.get("on"):
            u.SetWindowRgn(h, None, True)
            return True
        r = wintypes.RECT()
        u.GetWindowRect(h, ctypes.byref(r))
        W, Hh = r.right - r.left, r.bottom - r.top
        cr = content_rect(h)
        if cr:
            # точный способ: берём реальный прямоугольник страницы, строка заголовка отрезается без подгонки
            left, top = max(0, cr.left - r.left), max(0, cr.top - r.top)
            right, bottom = min(W, cr.right - r.left), min(Hh, cr.bottom - r.top)
        else:
            vw, vh = int(v.get("vw", 0)), int(v.get("vh", 0))
            side = max(0, (W - vw) // 2)
            left, right, bottom = side, W - side, Hh - side
            top = max(0, Hh - vh - side)
        top += int(v.get("adj", 0))
        if top < 0 or top > Hh // 2:
            top = max(0, min(top, Hh // 2))
        rad = 0 if u.IsZoomed(h) else int(v.get("rad", 0))
        if rad:
            rgn = g.CreateRoundRectRgn(left, top, right + 1, bottom + 1, rad * 2, rad * 2)
            # невидимые рамки оставляем частью окна, чтобы его можно было растягивать за края
            for (x0, y0, x1, y1) in ((0, top + rad, left, bottom - rad), (right, top + rad, W, bottom - rad),
                                     (left + rad, bottom, right - rad, Hh)):
                if x1 > x0 and y1 > y0:
                    strip = g.CreateRectRgn(x0, y0, x1, y1)
                    g.CombineRgn(rgn, rgn, strip, 2)
                    g.DeleteObject(strip)
        else:
            rgn = g.CreateRectRgn(left, top, right, bottom)
        u.SetWindowRgn(h, rgn, True)
    elif op == "rstart":
        r = wintypes.RECT()
        u.GetWindowRect(h, ctypes.byref(r))
        RSZ.update(l=r.left, t=r.top, r=r.right, b=r.bottom)
    elif op == "rmove":
        if RSZ and not u.IsZoomed(h) and isinstance(value, dict):
            e = str(value.get("edge", ""))
            dx, dy = int(value.get("dx", 0)), int(value.get("dy", 0))
            l, t, rr, b = RSZ["l"], RSZ["t"], RSZ["r"], RSZ["b"]
            if "e" in e:
                rr = max(l + 320, rr + dx)
            if "w" in e:
                l = min(rr - 320, l + dx)
            if "s" in e:
                b = max(t + 180, b + dy)
            if "n" in e:
                t = min(b - 180, t + dy)
            u.SetWindowPos(h, None, l, t, rr - l, b - t, 0x0004 | 0x0010)
    elif op == "dragstart":
        r = wintypes.RECT()
        u.GetWindowRect(h, ctypes.byref(r))
        DRAG["x"], DRAG["y"] = r.left, r.top
    elif op == "dragmove":
        if not u.IsZoomed(h) and isinstance(value, dict):
            u.SetWindowPos(h, None, DRAG.get("x", 0) + int(value.get("dx", 0)),
                           DRAG.get("y", 0) + int(value.get("dy", 0)), 0, 0, 0x0001 | 0x0004 | 0x0010)
    return True


def merge_prefs(upd):
    """Дописываем настройки в файл, ничего не теряя (геометрия окна хранится там же)."""
    with PREF_LOCK:
        cur = read_json(PREFS, {})
        cur.update(upd)
        write_json(PREFS, cur)


def restore_job():
    """Ждём появления окна и возвращаем ему прошлые размер и положение."""
    try:
        t0 = time.time()
        h = 0
        while time.time() - t0 < 25 and not h:
            h = find_hwnd(TITLE["v"])
            if not h:
                time.sleep(0.1)
        pr = read_json(PREFS, {})
        geo = pr.get("geo")
        if h and geo and pr.get("remember", 1):
            u, _ = _win_api()
            x, y, w, hh = clamp_geo(geo)
            u.SetWindowPos(h, None, x, y, w, hh, 0x0004 | 0x0010)
            if geo.get("max"):
                u.ShowWindow(h, 3)
    except Exception:
        pass
    GEO["ready"] = True


def geo_loop():
    """Раз в секунду запоминаем, где окно и какого оно размера."""
    last = None
    while True:
        time.sleep(1.0)
        try:
            if not GEO["ready"]:
                continue
            if not read_json(PREFS, {}).get("remember", 1):
                continue
            h = find_hwnd(TITLE["v"])
            if not h:
                continue
            u, _ = _win_api()
            if u.IsIconic(h):
                continue
            if u.IsZoomed(h):
                cur = dict(last or {}, max=1)
                if not last:
                    continue
            else:
                r = wintypes.RECT()
                u.GetWindowRect(h, ctypes.byref(r))
                cur = {"x": r.left, "y": r.top, "w": r.right - r.left, "h": r.bottom - r.top, "max": 0}
            if cur != last:
                merge_prefs({"geo": cur})
                last = cur
        except Exception:
            pass


def dpi_scale():
    try:
        return max(1.0, ctypes.windll.user32.GetDpiForSystem() / 96.0)
    except Exception:
        return 1.0


def norm_key(title):
    """Название песни без ремиксов/версий/исполнителя -> ключ для сравнения."""
    t = title.lower()
    t = re.sub(r"[\(\[\{].*?[\)\]\}]", " ", t)
    t = re.sub(r"\b(feat|ft)\b.*", " ", t)
    parts = re.split(r"\s[-–—]\s", t)
    keep = [p for p in parts if not re.search(r"\b(" + NOISE + r")\b", p)] or parts
    t = keep[-1]
    t = re.sub(r"\b(" + NOISE + r")\b", " ", t)
    return re.sub(r"[\W_]+", "", t)


class SC:
    def __init__(self, client_id, token):
        self.cid = client_id.strip()
        self.token = token.strip().replace("OAuth ", "")

    def req(self, method, path, params=None, body=None):
        url = path if path.startswith("http") else API + path
        q = dict(params or {})
        q["client_id"] = self.cid
        url += ("&" if "?" in url else "?") + urllib.parse.urlencode(q)
        data = json.dumps(body).encode() if body is not None else (b"" if method in ("PUT", "POST", "DELETE") else None)
        r = urllib.request.Request(url, data=data, method=method)
        r.add_header("Authorization", "OAuth " + self.token)
        r.add_header("User-Agent", "Mozilla/5.0")
        r.add_header("Accept", "application/json")
        if data:
            r.add_header("Content-Type", "application/json")
        try:
            with urllib.request.urlopen(r, timeout=30) as resp:
                raw = resp.read()
        except urllib.error.HTTPError as e:
            raise RuntimeError(f"SoundCloud ответил HTTP {e.code} на {path}. "
                               f"Проверь client_id и токен (они могли устареть).")
        except urllib.error.URLError as e:
            raise RuntimeError("Нет связи с SoundCloud: " + str(e.reason))
        time.sleep(0.1)
        return json.loads(raw) if raw else {}

    def paged(self, path, params=None, limit_items=10**9):
        out, url = [], path
        params = dict(params or {})
        params.setdefault("limit", 200)
        while url and len(out) < limit_items:
            d = self.req("GET", url, params)
            out += d.get("collection", [])
            url, params = d.get("next_href"), {}
        return out[:limit_items]

    def me(self):
        return self.req("GET", "/me")

    def playlists(self, uid):
        return self.paged(f"/users/{uid}/playlists_without_albums", {"limit": 50})

    def playlist_track_ids(self, pid):
        d = self.req("GET", f"/playlists/{pid}", {"representation": "full"})
        return [t["id"] for t in d.get("tracks", [])]

    def tracks(self, ids):
        info = {}
        for i in range(0, len(ids), 30):
            chunk = ids[i:i + 30]
            for t in self.req("GET", "/tracks", {"ids": ",".join(map(str, chunk))}):
                info[t["id"]] = t
        return info


def client():
    cfg = read_json(CFG, {})
    if not cfg.get("client_id") or not cfg.get("token"):
        raise RuntimeError("not_configured")
    return SC(cfg["client_id"], cfg["token"])


def pub(t):
    u = t.get("user") or {}
    return {"id": t["id"], "title": t.get("title", ""), "artist": u.get("username", ""),
            "url": t.get("permalink_url", ""),
            "art": t.get("artwork_url") or u.get("avatar_url") or "",
            "dur": t.get("duration", 0)}


def load_likes():
    with LIKE_LOCK:
        d = read_json(LIKES, [])
    return d if isinstance(d, list) else []


def save_likes(lst):
    with LIKE_LOCK:
        write_json(LIKES, lst)


def sync_like(tid, on):
    """Пробуем поставить/снять лайк в самом SoundCloud. Если не пускают, больше не стучимся."""
    if not SYNC["ok"]:
        return {"synced": False, "note": SYNC["note"]}
    try:
        sc = client()
        uid = sc.me()["id"]
        sc.req("PUT" if on else "DELETE", f"/users/{uid}/track_likes/{tid}")
        return {"synced": True}
    except Exception as e:
        if "HTTP 40" in str(e):
            SYNC["ok"] = False
            SYNC["note"] = "SoundCloud не принимает лайки из приложения (защита от ботов)"
            return {"synced": False, "note": SYNC["note"]}
        return {"synced": False, "note": "не удалось связаться с SoundCloud"}


def build_wave(sc, exclude):
    uid = sc.me()["id"]
    sc_likes = [x["track"] for x in sc.paged(f"/users/{uid}/track_likes", {"limit": 200}, 600)
                if x.get("track")]
    local = load_likes()
    if not sc_likes and not local:
        raise RuntimeError("Лайков пока нет: полайкай несколько треков здесь или на SoundCloud")
    liked_ids = {t["id"] for t in sc_likes} | {l["id"] for l in local}
    seen = ({norm_key(t.get("title", "")) for t in sc_likes}
            | {norm_key(l.get("title", "")) for l in local})
    fresh = sorted(local, key=lambda l: l.get("t", 0), reverse=True)[:8]
    fresh_ids = {l["id"] for l in fresh}
    pool = [t for t in sc_likes if t["id"] not in fresh_ids]
    seeds = fresh + random.sample(pool, min(max(SEEDS - len(fresh), 0), len(pool)))

    def related(t):
        try:
            return sc.req("GET", f"/tracks/{t['id']}/related", {"limit": 25}).get("collection", [])
        except Exception:
            return []

    with ThreadPoolExecutor(6) as ex:
        results = list(ex.map(related, seeds))
    found = []
    for lst in results:
        for t in lst:
            k = norm_key(t.get("title", ""))
            if t["id"] in liked_ids or t["id"] in exclude or len(k) < 5 or k in seen:
                continue
            if t.get("access", "playable") == "blocked":
                continue
            if t.get("embeddable_by", "all") != "all":
                continue
            seen.add(k)
            found.append(t)
    random.shuffle(found)
    return [pub(t) for t in found[:WAVE_SIZE]]


class H(BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def log_message(self, *a):
        pass

    def send(self, code, body, ctype="application/json; charset=utf-8"):
        if isinstance(body, (dict, list)):
            body = json.dumps(body, ensure_ascii=False)
        b = body.encode("utf-8")
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(b)))
        self.send_header("Cache-Control", "no-store")
        self.end_headers()
        self.wfile.write(b)

    def guard(self):
        if self.headers.get("Host", "") not in (f"127.0.0.1:{PORT}", f"localhost:{PORT}"):
            self.send(403, {"error": "forbidden"})
            return False
        return True

    def body_json(self):
        n = int(self.headers.get("Content-Length", 0) or 0)
        if n > 12_000_000:
            return {}
        try:
            return json.loads(self.rfile.read(n) or b"{}")
        except Exception:
            return {}

    def do_GET(self):
        global LAST_PING
        if not self.guard():
            return
        u = urllib.parse.urlparse(self.path)
        if u.path == "/":
            return self.send(200, PAGE.replace("__KEY__", KEY), "text/html; charset=utf-8")
        if self.headers.get("X-Key") != KEY:
            return self.send(403, {"error": "forbidden"})
        try:
            if u.path == "/api/ping":
                LAST_PING = time.time()
                t = urllib.parse.parse_qs(u.query).get("t", [""])[0]
                if t:
                    TITLE["v"] = t[:300]
                return self.send(200, {"ok": True})
            if u.path == "/api/status":
                cfg = read_json(CFG, {})
                res = SHORT["res"]
                if res == "created":
                    SHORT["res"] = "exists"
                return self.send(200, {"configured": bool(cfg.get("client_id") and cfg.get("token")),
                                       "client_id": cfg.get("client_id", ""),
                                       "name": cfg.get("name", ""),
                                       "shortcut": res, "short_err": SHORT["err"], "lnks": lnk_paths(), "win": os.name == "nt",
                                       "prefs": read_json(PREFS, {}),
                                       "likes": [l.get("id") for l in load_likes()]})
            if u.path == "/api/bg":
                return self.send(200, {"data": read_json(BGFILE, {}).get("data", "")})
            if u.path == "/api/wave":
                q = urllib.parse.parse_qs(u.query).get("exclude", [""])[0]
                ex = {int(x) for x in q.split(",") if x.isdigit()}
                return self.send(200, {"tracks": build_wave(client(), ex)})
            self.send(404, {"error": "not found"})
        except RuntimeError as e:
            self.send(400, {"error": str(e)})
        except Exception as e:
            self.send(500, {"error": "Внутренняя ошибка: " + str(e)})

    def do_POST(self):
        global LAST_PING
        if not self.guard():
            return
        if self.headers.get("X-Key") != KEY:
            return self.send(403, {"error": "forbidden"})
        u = urllib.parse.urlparse(self.path)
        d = self.body_json()
        try:
            if u.path == "/api/prefs":
                num = (int, float)
                allowed = {"theme": str, "viz": str, "bg": str, "tab": str,
                           "scale": num, "volume": num, "dim": num, "bgb": num, "glass": num,
                           "panel": num, "sat": num, "spec": num, "refract": num, "refrStr": num,
                           "bezel": num, "disp": num, "opacity": num, "hideBar": num, "cropAdj": num, "glow": num,
                           "top": num, "remember": num, "mini": num, "nw": num, "nh": num, "v": num}
                clean = {k: d[k] for k in allowed if k in d and isinstance(d[k], allowed[k])}
                merge_prefs(clean)
                return self.send(200, {"ok": True})
            if u.path == "/api/like":
                tr = d.get("track") or {}
                tid = tr.get("id")
                if not isinstance(tid, int):
                    raise RuntimeError("Не понял, какой трек лайкать")
                on = bool(d.get("on"))
                lst = [l for l in load_likes() if l.get("id") != tid]
                if on:
                    item = {k: tr.get(k) for k in ("id", "title", "artist", "url", "art", "dur")}
                    item["t"] = time.time()
                    lst.append(item)
                save_likes(lst)
                return self.send(200, {"ok": True, **sync_like(tid, on)})
            if u.path == "/api/bg":
                data = d.get("data", "")
                if data and (len(data) > 8_000_000 or
                             not re.match(r"^data:image/(jpeg|png|webp);base64,[A-Za-z0-9+/=]+$", data)):
                    raise RuntimeError("Картинка не подходит (нужна jpeg/png/webp до 8 МБ)")
                write_json(BGFILE, {"data": data})
                return self.send(200, {"ok": True})
            if u.path == "/api/config":
                old = read_json(CFG, {})
                cid = (d.get("client_id") or old.get("client_id") or "").strip()
                tok = (d.get("token") or old.get("token") or "").strip()
                if not cid or not tok:
                    raise RuntimeError("Заполни client_id и токен")
                me = SC(cid, tok).me()
                name = me.get("username", "")
                write_json(CFG, {"client_id": cid, "token": tok, "name": name})
                return self.send(200, {"ok": True, "name": name})
            if u.path == "/api/logout":
                try:
                    CFG.unlink()
                except FileNotFoundError:
                    pass
                return self.send(200, {"ok": True})
            if u.path == "/api/shortcut":
                res = ensure_shortcut(True)
                SHORT["res"] = "exists" if res == "created" else SHORT["res"]
                return self.send(200, {"ok": res == "created", "res": res, "err": SHORT["err"]})
            if u.path == "/api/win":
                ok = win_op(str(d.get("title", "")), d.get("op"), d.get("value"))
                return self.send(200, {"ok": ok})
            if u.path == "/api/bye":
                LAST_PING = time.time() - IDLE_EXIT + 4
                return self.send(200, {"ok": True})
            self.send(404, {"error": "not found"})
        except RuntimeError as e:
            self.send(400, {"error": str(e)})
        except Exception as e:
            self.send(500, {"error": "Внутренняя ошибка: " + str(e)})


def find_browser():
    cands = []
    for k in ("ProgramFiles", "ProgramFiles(x86)", "LocalAppData"):
        base = os.environ.get(k)
        if base:
            cands += [Path(base) / "Microsoft/Edge/Application/msedge.exe",
                      Path(base) / "Google/Chrome/Application/chrome.exe"]
    for n in ("msedge", "chrome", "google-chrome", "chromium"):
        w = shutil.which(n)
        if w:
            cands.append(Path(w))
    return next((c for c in cands if c.exists()), None)


def main():
    global PORT
    if os.name == "nt":      # чтобы координаты окна считались в реальных пикселях
        try:
            ctypes.windll.shcore.SetProcessDpiAwareness(2)
        except Exception:
            try:
                ctypes.windll.user32.SetProcessDPIAware()
            except Exception:
                pass
    migrate_old_files()
    threading.Thread(target=shortcut_job, daemon=True).start()
    if os.name == "nt":
        _win_api()
        threading.Thread(target=restore_job, daemon=True).start()
        threading.Thread(target=geo_loop, daemon=True).start()
    else:
        GEO["ready"] = True
    srv = None
    for p in PORTS:
        try:
            PORT = p
            srv = ThreadingHTTPServer(("127.0.0.1", p), H)
            break
        except OSError:
            continue
    if not srv:
        raise SystemExit("Не нашёл свободный порт 8765-8775")
    threading.Thread(target=srv.serve_forever, daemon=True).start()
    url = f"http://127.0.0.1:{PORT}/"
    b = find_browser()
    if b:
        size = ["--window-size=1100,720"]
        pr = read_json(PREFS, {})
        g = pr.get("geo")
        if os.name == "nt" and g and pr.get("remember", 1):
            try:
                sc = dpi_scale()
                size = [f"--window-size={int(g['w'] / sc)},{int(g['h'] / sc)}",
                        f"--window-position={int(g['x'] / sc)},{int(g['y'] / sc)}"]
            except Exception:
                pass
        subprocess.Popen([str(b), f"--app={url}", *size,
                          "--autoplay-policy=no-user-gesture-required",
                          f"--user-data-dir={PROFILE}", "--no-first-run",
                          "--no-default-browser-check"])
    else:
        webbrowser.open(url)
    start = time.time()
    while True:
        time.sleep(1)
        if LAST_PING and time.time() - LAST_PING > IDLE_EXIT:
            break
        if not LAST_PING and time.time() - start > 90:
            break
    srv.shutdown()


PAGE = r"""<!doctype html>
<html lang="ru"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width,initial-scale=1">
<meta name="theme-color" id="tc" content="#0b0620">
<title>Моя волна</title>
<style>
*{box-sizing:border-box;margin:0}
[hidden]{display:none!important}
html{font-size:16px;background:var(--bg1,#0b0620);color-scheme:dark}
[data-theme=light]{color-scheme:light}
*{scrollbar-width:none}
::-webkit-scrollbar{display:none;width:0;height:0}
:root,[data-theme=neon]{--bg1:#0b0620;--bg2:#220b46;--a1:#b44cff;--a2:#ff3d9a;--tx:#fff;--mut:rgba(255,255,255,.72);--shc:8,4,20;
 --g1:rgba(255,255,255,.20);--g2:rgba(255,255,255,.05);--gbd:rgba(255,255,255,.30);--gsh:rgba(0,0,0,.5);--cp:rgba(255,255,255,.12);--gb:24px;--dim:.35;--bgb:70px}
[data-theme=yandex]{--bg1:#0c0c0c;--bg2:#1d1b12;--a1:#ffdb4d;--a2:#ff6a2b;--shc:0,0,0}
[data-theme=vk]{--bg1:#08142b;--bg2:#10305c;--a1:#4a90ff;--a2:#2fd0ff;--shc:4,12,30}
[data-theme=aurora]{--bg1:#03130e;--bg2:#08303a;--a1:#3dffb0;--a2:#4d8dff;--tx:#eafff6;--mut:rgba(234,255,246,.72);--shc:2,14,12}
[data-theme=sunset]{--bg1:#1c0a12;--bg2:#4a1424;--a1:#ff8a3d;--a2:#ff3d6e;--tx:#fff3ee;--mut:rgba(255,243,238,.72);--shc:24,6,12}
[data-theme=ocean]{--bg1:#02141f;--bg2:#06394d;--a1:#22d3ee;--a2:#3b82f6;--shc:2,16,24}
[data-theme=rose]{--bg1:#220a18;--bg2:#4a1636;--a1:#ff7eb6;--a2:#ffb86b;--shc:30,8,22}
[data-theme=forest]{--bg1:#07140a;--bg2:#123420;--a1:#7cff6b;--a2:#2dd4a7;--shc:4,16,8}
[data-theme=cyber]{--bg1:#05050a;--bg2:#0b1020;--a1:#00e68a;--a2:#ff2bd6;--shc:2,2,8}
[data-theme=midnight]{--bg1:#070b1c;--bg2:#141c4a;--a1:#f5b83d;--a2:#6c7bff;--shc:4,6,20}
[data-theme=mono]{--bg1:#101012;--bg2:#2a2a30;--a1:#8d95aa;--a2:#cfd3de;--shc:6,6,8}
[data-theme=light]{--bg1:#f6f6fb;--bg2:#dfe2f4;--a1:#6a5cff;--a2:#ff5c9a;--tx:#17172b;--mut:rgba(23,23,43,.66);--shc:255,255,255;
 --g1:rgba(255,255,255,.66);--g2:rgba(255,255,255,.30);--gbd:rgba(255,255,255,.9);--gsh:rgba(70,70,130,.30);--cp:rgba(0,0,0,.06)}
body{font-family:"Segoe UI",system-ui,-apple-system,sans-serif;color:var(--tx);height:100vh;overflow:hidden;isolation:isolate;
 background:linear-gradient(135deg,var(--bg1),var(--bg2),var(--bg1));background-size:300% 300%;animation:flow 22s ease infinite}
body[data-bg=solid]{background:var(--bg1);animation:none}
@keyframes flow{0%,100%{background-position:0 50%}50%{background-position:100% 50%}}
#bg{position:fixed;inset:-12%;background-size:cover;background-position:center;filter:blur(var(--bgb)) saturate(1.6);opacity:0;z-index:-4;transition:opacity .6s}
body[data-bg=cover] #bg,body[data-bg=custom] #bg{opacity:.85}
#mesh{position:fixed;inset:0;z-index:-4;opacity:0;transition:opacity .6s;overflow:hidden}
#mesh i{position:absolute;width:55vmax;height:55vmax;border-radius:50%;filter:blur(90px);opacity:.7;animation:drift 22s ease-in-out infinite alternate}
#mesh i:nth-child(1){background:var(--a1);left:-15vmax;top:-18vmax}
#mesh i:nth-child(2){background:var(--a2);right:-18vmax;bottom:-22vmax;animation-duration:28s;animation-delay:-8s}
#mesh i:nth-child(3){background:var(--a1);left:34vw;top:28vh;width:36vmax;height:36vmax;opacity:.4;animation-duration:34s;animation-delay:-14s}
@keyframes drift{to{transform:translate(12vmax,8vmax) scale(1.18)}}
body[data-bg=mesh] #mesh{opacity:1}
#stars{position:fixed;inset:0;z-index:-4;opacity:0;transition:opacity .6s}
#stars i{position:absolute;border-radius:50%;background:var(--tx);animation:tw 3.5s ease-in-out infinite}
@keyframes tw{50%{opacity:.12}}
body[data-bg=stars] #stars{opacity:1}
#shade{position:fixed;inset:0;background:rgba(var(--shc),var(--dim));z-index:-2}
#viz{position:fixed;inset:0;width:100vw;height:100vh;z-index:-1;pointer-events:none}
button{font:inherit;color:inherit;cursor:pointer}
body{-webkit-user-select:none;user-select:none}input{-webkit-user-select:text;user-select:text}
.wc{padding:.45rem .8rem}body:not(.nobar) .wc{display:none}

/* ===== жидкое стекло в стиле iOS 26 ===== */
:root{--sat:1.9;--spec:.85;--sheen:.35}
.ghost,.cb,#queue,.card,#meta,.tools,#heroNote{position:relative}
.ghost,.cb,#queue,.card,#toast,#meta,.tools,#heroNote:not(:empty){
 background:radial-gradient(120% 70% at 14% 0%,rgba(255,255,255,var(--hl,.26)),transparent 60%),linear-gradient(135deg,var(--g1),var(--g2) 55%,var(--g1));
 -webkit-backdrop-filter:blur(var(--gb)) var(--lf,contrast(1)) saturate(var(--sat)) brightness(1.06);
 backdrop-filter:blur(var(--gb)) var(--lf,contrast(1)) saturate(var(--sat)) brightness(1.06);
 border:1px solid rgba(255,255,255,.10);
 box-shadow:inset 0 0 0 .5px rgba(255,255,255,.16),inset 0 1.5px 3px -1px rgba(255,255,255,.55),inset 0 -2px 7px -3px rgba(255,255,255,.22),inset 0 0 24px rgba(255,255,255,.05),0 16px 40px -16px var(--gsh),0 2px 8px -3px rgba(0,0,0,.2)}
/* бликующая кромка: свет сверху-слева и снизу-справа, как у стекла в iOS 26 */
:is(.ghost,.cb,#queue,.card,#toast,#meta,.tools,#heroNote:not(:empty))::before{content:"";position:absolute;inset:0;border-radius:inherit;padding:1.4px;pointer-events:none;opacity:var(--spec);
 background:conic-gradient(from 200deg at 50% 50%,rgba(255,255,255,.95),rgba(255,255,255,.14) 16%,rgba(255,255,255,0) 34%,rgba(255,255,255,.08) 52%,rgba(255,255,255,.8) 70%,rgba(255,255,255,.12) 86%,rgba(255,255,255,.95));
 -webkit-mask:linear-gradient(#000 0 0) content-box,linear-gradient(#000 0 0);-webkit-mask-composite:xor;mask-composite:exclude}
/* живой блик, который идёт за курсором */
:is(.ghost,.cb,#queue,.card,#toast,#meta,.tools,#heroNote:not(:empty))::after{content:"";position:absolute;inset:0;border-radius:inherit;pointer-events:none;opacity:0;transition:opacity .4s;
 background:radial-gradient(circle at var(--mx,50%) var(--my,0%),rgba(255,255,255,.22),rgba(255,255,255,0) 40%)}
:is(.ghost,.cb,#queue,.card,#toast,#meta,.tools,#heroNote:not(:empty)):hover::after{opacity:var(--sheen)}
/* вложенное стекло: блюр берёт родитель, у детей остаётся только блик */
#meta .cb,.card .cb,.card .chip,.card .seg,#queue li{-webkit-backdrop-filter:none;backdrop-filter:none}

#app{height:100vh;display:grid;grid-template-columns:minmax(0,1fr) clamp(13rem,24vw,19rem);grid-template-rows:auto minmax(0,1fr);gap:clamp(.4rem,1.6vh,1rem) clamp(.8rem,2vw,1.6rem);padding:clamp(.5rem,1.6vh,1rem) clamp(.7rem,2vw,1.6rem) clamp(.7rem,2vh,1.4rem)}
header{grid-column:1/-1;display:flex;justify-content:flex-end;align-items:center;min-height:2.6rem}
.tools{display:flex;gap:.15rem;padding:.3rem;border-radius:999px;align-items:center}
.ghost{padding:.45rem .95rem;border-radius:999px;color:var(--tx);transition:.25s}
.ghost:hover,.ghost.on{background:linear-gradient(135deg,var(--a1),var(--a2));color:#fff}
.tools .ghost{height:2.4rem;min-width:2.4rem;padding:0 .75rem;background:none;border:0;box-shadow:none;-webkit-backdrop-filter:none;backdrop-filter:none}
.tools .ghost:hover,.tools .ghost.on{background:rgba(255,255,255,.22);box-shadow:inset 0 1px 1px rgba(255,255,255,.55);color:var(--tx)}
[data-theme=light] .tools .ghost:hover{background:rgba(0,0,0,.07)}
#hd .tools .ghost::before,#hd .tools .ghost::after{content:none}
#wClose:hover{background:rgba(255,69,100,.9);color:#fff}
#hero{grid-column:1/-1;display:grid;place-items:center;align-content:center;gap:clamp(.5rem,2.4vh,1.6rem);min-height:0;min-width:0;text-align:center}
#hero>*{animation:rise .8s cubic-bezier(.2,.9,.25,1) both}
#hero>:nth-child(2){animation-delay:.08s}#hero>:nth-child(3){animation-delay:.16s}#hero>:nth-child(4){animation-delay:.24s}#hero>:nth-child(5){animation-delay:.32s}
@keyframes rise{from{opacity:0;transform:translateY(1.2rem) scale(.98)}}
#heroGreet{padding:.4rem 1rem;border-radius:999px;font-size:.9rem;color:var(--tx);background:linear-gradient(135deg,rgba(255,255,255,.18),rgba(255,255,255,.05));
 border:1px solid rgba(255,255,255,.22);box-shadow:inset 0 1px 1px rgba(255,255,255,.4)}
#heroGreet:empty{display:none}
.orbwrap{position:relative;display:grid;place-items:center;padding:clamp(.4rem,2vh,1.6rem)}
.orbwrap::before{content:"";position:absolute;inset:-6%;border-radius:50%;background:conic-gradient(from 0deg,var(--a1),var(--a2),var(--a1));filter:blur(3rem);opacity:.26;animation:spin 14s linear infinite;pointer-events:none}
#orb{--orb:clamp(8rem,min(16rem,34vh,44vw),16rem);position:relative;width:var(--orb);height:var(--orb);padding:0;border:0;border-radius:50%;background:none;color:#fff;
 display:grid;place-items:center;text-shadow:0 2px 14px rgba(0,0,0,.4);
 box-shadow:0 0 5rem -1.2rem var(--a1),0 2.2rem 3.5rem -1.8rem rgba(0,0,0,.65);
 animation:breathe 4.2s ease-in-out infinite;transition:scale .4s cubic-bezier(.34,1.56,.64,1),box-shadow .4s}
#orb:hover{scale:1.07;box-shadow:0 0 7rem -.6rem var(--a2),0 2.2rem 3.5rem -1.8rem rgba(0,0,0,.65)}
#orb:active{scale:.96}
#orb .o-in{position:absolute;inset:0;border-radius:50%;overflow:hidden;isolation:isolate;border:1px solid rgba(255,255,255,.55);
 background:radial-gradient(circle at 50% 55%,color-mix(in srgb,var(--a1) 55%,var(--bg1)),color-mix(in srgb,var(--a2) 35%,var(--bg1)) 80%)}
#orb .o-in::after{content:"";position:absolute;inset:0;border-radius:50%;z-index:3;pointer-events:none;
 box-shadow:inset 0 0 2.4rem rgba(255,255,255,.3),inset 0 2px 3px rgba(255,255,255,.9),inset 0 -1.4rem 2rem -1rem rgba(255,255,255,.45)}
.o-b{position:absolute;width:72%;height:72%;border-radius:50%;filter:blur(1.1rem);mix-blend-mode:screen;opacity:.95}
.o-b1{left:-12%;top:-8%;background:var(--a1);animation:bl1 7s ease-in-out infinite alternate}
.o-b2{right:-16%;bottom:-12%;background:var(--a2);animation:bl2 9s ease-in-out infinite alternate}
.o-b3{width:46%;height:46%;left:28%;top:32%;background:color-mix(in srgb,var(--a1) 50%,#fff);opacity:.7;animation:bl3 6s ease-in-out infinite alternate}
.o-spin{position:absolute;inset:-25%;mix-blend-mode:overlay;animation:spin 9s linear infinite;
 background:conic-gradient(from 0deg,transparent 0,rgba(255,255,255,.4) 12%,transparent 32%,color-mix(in srgb,var(--a2) 70%,transparent) 55%,transparent 75%)}
.o-gloss{position:absolute;inset:0;z-index:2;background:radial-gradient(ellipse 58% 34% at 34% 18%,rgba(255,255,255,.8),rgba(255,255,255,0) 72%),radial-gradient(ellipse 46% 22% at 62% 96%,rgba(255,255,255,.28),rgba(255,255,255,0))}
.o-lbl{position:relative;z-index:4;display:grid;justify-items:center;gap:.55rem;pointer-events:none}
.o-play{display:grid;place-items:center;width:3.4rem;height:3.4rem;border-radius:50%;background:rgba(255,255,255,.22);border:1px solid rgba(255,255,255,.65);
 box-shadow:inset 0 1px 2px rgba(255,255,255,.8),0 .6rem 1.6rem -.4rem rgba(0,0,0,.45);transition:transform .35s cubic-bezier(.34,1.56,.64,1)}
.o-play svg{width:1.7rem;height:1.7rem;fill:currentColor;margin-left:.15rem}
#orb:hover .o-play{transform:scale(1.12)}
.o-t{font-size:1.2rem;font-weight:700;letter-spacing:.02em}
#orb::before,#orb::after{content:"";position:absolute;inset:0;border-radius:50%;border:2px solid var(--a1);animation:rip 3.6s ease-out infinite;pointer-events:none}
#orb::after{animation-delay:1.8s;border-color:var(--a2)}
#orb.busy{animation:breathe .9s ease-in-out infinite}
#orb.busy .o-b,#orb.busy .o-spin{animation-duration:2.2s}
@keyframes bl1{to{transform:translate(42%,34%) scale(1.15)}}
@keyframes bl2{to{transform:translate(-46%,-30%) scale(.88)}}
@keyframes bl3{to{transform:translate(-26%,36%) scale(1.35)}}
@keyframes breathe{0%,100%{transform:scale(1)}50%{transform:scale(1.035)}}
@keyframes rip{from{transform:scale(1);opacity:.7}to{transform:scale(1.8);opacity:0}}
@keyframes spin{to{transform:rotate(360deg)}}
@keyframes shine{to{background-position:200% 0}}
#heroHead{display:grid;gap:.4rem;justify-items:center}
#heroTitle{font-size:clamp(1.8rem,5.2vw,3.4rem);line-height:1.05;font-weight:800;letter-spacing:-.01em;
 background:linear-gradient(90deg,var(--tx),var(--a1),var(--a2),var(--tx));background-size:200% 100%;-webkit-background-clip:text;background-clip:text;
 -webkit-text-fill-color:transparent;color:transparent;animation:shine 7s linear infinite}
#heroSub{color:var(--mut);font-size:clamp(.85rem,1.5vw,1.05rem);max-width:30rem;line-height:1.45}
#heroChips{display:flex;flex-wrap:wrap;justify-content:center;gap:.5rem}
.hc{padding:.38rem .85rem;border-radius:999px;font-size:.82rem;color:var(--mut);background:linear-gradient(135deg,rgba(255,255,255,.16),rgba(255,255,255,.04));
 border:1px solid rgba(255,255,255,.2);box-shadow:inset 0 1px 1px rgba(255,255,255,.35)}
#heroNote{color:var(--mut);text-align:center;max-width:30rem;border-radius:999px;padding:.6rem 1.3rem;font-size:.9rem}
@media(max-height:640px){#heroSub,#heroChips{display:none}}
@media(max-height:470px){#heroHead,#heroGreet{display:none}}
#player{--cv:clamp(6rem,min(21rem,38vw,100vh - 8rem),44rem);display:grid;grid-template-columns:auto minmax(0,1fr);gap:clamp(1rem,3vw,2.4rem);align-items:center;min-height:0;min-width:0}
#cover{width:var(--cv);height:var(--cv);flex:none;aspect-ratio:1;border-radius:1.7rem;background:linear-gradient(135deg,var(--a1),var(--a2)) center/cover;border:1px solid rgba(255,255,255,.45);
 box-shadow:0 1.6rem 4.5rem -1rem var(--a1),0 0 0 6px rgba(255,255,255,.10),inset 0 1px 2px rgba(255,255,255,.7),inset 0 0 1.5rem rgba(255,255,255,.12);transition:transform .12s ease-out}
#meta{min-width:0;display:grid;gap:1rem;padding:1.5rem 1.7rem;border-radius:1.9rem}
#title{font-size:clamp(1.4rem,3vw,2.5rem);line-height:1.15;font-weight:700;overflow:hidden;display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical}
#artist{font-size:1.2rem;color:var(--mut)}
#scLink{color:var(--mut);font-size:.85rem;text-decoration:none}
#scLink:hover{color:var(--a1)}
.row{display:flex;align-items:center;gap:.8rem}
.time{font-variant-numeric:tabular-nums;color:var(--mut);font-size:.85rem;min-width:2.8rem}
input[type=range]{-webkit-appearance:none;appearance:none;height:.55rem;border-radius:99px;outline:0;cursor:pointer;--p:0%;
 background:linear-gradient(90deg,var(--a1) var(--p),rgba(255,255,255,.2) var(--p));flex:1;min-width:0;
 border:1px solid rgba(255,255,255,.28);box-shadow:inset 0 1px 3px rgba(0,0,0,.3),0 1px 0 rgba(255,255,255,.15)}
input[type=range]::-webkit-slider-thumb{-webkit-appearance:none;width:1.15rem;height:1.15rem;border-radius:50%;border:1px solid rgba(255,255,255,.9);
 background:radial-gradient(circle at 35% 28%,#fff,rgba(255,255,255,.55));box-shadow:0 0 .9rem var(--a1),inset 0 -2px 3px rgba(0,0,0,.15)}
#controls{display:flex;align-items:center;gap:.7rem;flex-wrap:wrap}
.cb{width:2.9rem;height:2.9rem;border-radius:50%;font-size:1.1rem;color:var(--tx);transition:.2s}
.cb:hover{background:linear-gradient(135deg,var(--a1),var(--a2));color:#fff;transform:scale(1.08)}
#bPlay{width:3.8rem;height:3.8rem;font-size:1.5rem;background:linear-gradient(135deg,var(--a1),var(--a2));color:#fff;box-shadow:inset 0 1px 1px rgba(255,255,255,.6),0 .5rem 2rem -.3rem var(--a1)}
.vol{display:flex;align-items:center;gap:.5rem;flex:1 1 100%;margin-top:.3rem}
.vol .cb{width:2.4rem;height:2.4rem;font-size:1rem}
.vol input{max-width:14rem}
#queue{position:relative;display:flex;flex-direction:column;min-height:0;border-radius:1.9rem;padding:1rem}
#queue h3{font-size:.95rem;color:var(--mut);margin-bottom:.6rem;font-weight:600}
#list{list-style:none;padding:0;overflow:auto;flex:1}
#list li{padding:.5rem .6rem;border-radius:.9rem;cursor:pointer;font-size:.9rem;display:grid;gap:.1rem;transition:background .15s;border:1px solid transparent}
#list li:hover{background:rgba(255,255,255,.16);border-color:var(--gbd)}
#list li.liked b::before{content:"❤ ";color:var(--a2)}
#list li.cur.liked b::before{color:#fff}
#bLike{margin-left:auto;font-size:1.3rem}
#bLike.liked{color:#ff4d79;background:rgba(255,77,121,.2);animation:pop .35s}
@keyframes pop{50%{transform:scale(1.35)}}
#list li.cur{background:linear-gradient(90deg,var(--a1),var(--a2));color:#fff;box-shadow:inset 0 1px 1px rgba(255,255,255,.5)}
#list li b{font-weight:600;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#list li small{opacity:.7;white-space:nowrap;overflow:hidden;text-overflow:ellipsis}
#sc{position:fixed;left:-9999px;top:0;width:300px;height:120px;border:0}
#toast{position:fixed;left:50%;bottom:1.6rem;transform:translate(-50%,2rem);opacity:0;color:var(--tx);
 padding:.75rem 1.3rem;border-radius:999px;transition:.3s;pointer-events:none;z-index:20;max-width:90vw;text-align:center}
#toast.show{opacity:1;transform:translate(-50%,0)}
#toast.err{background:linear-gradient(135deg,rgba(255,77,109,.9),rgba(201,24,74,.9));color:#fff}

/* ===== настройки ===== */
.modal{position:fixed;inset:0;background:rgba(0,0,0,.22);display:grid;place-items:center;z-index:10}
.modal::before{content:"";position:absolute;inset:0;-webkit-backdrop-filter:blur(10px);backdrop-filter:blur(10px)}
.modal:not([hidden]) .card{animation:sheetIn .5s cubic-bezier(.2,.9,.25,1.12)}
@keyframes sheetIn{from{opacity:0;transform:translateY(1.4rem) scale(.95)}}
.card{position:relative;z-index:1;color:var(--tx)}
.sheet{width:min(36rem,94vw);height:min(46rem,92vh);display:flex;flex-direction:column;gap:.9rem;padding:1.15rem 1.2rem 1rem;border-radius:2.2rem;overflow:hidden}
.sheet-head{display:flex;align-items:center;gap:.7rem;flex:none}
.sheet-head h2{flex:1;font-size:1.3rem;font-weight:700}
.saved{font-size:.78rem;color:var(--mut);opacity:0;transition:opacity .35s}.saved.on{opacity:1}
.card h4{font-size:.76rem;font-weight:600;text-transform:uppercase;letter-spacing:.08em;color:var(--mut);padding:0 .5rem;margin-bottom:-.4rem}
.card label.f{font-size:.85rem;color:var(--mut);display:grid;gap:.35rem}
.card input[type=text],.card input[type=password]{background:rgba(255,255,255,.1);border:1px solid var(--gbd);border-radius:1rem;padding:.65rem .9rem;color:var(--tx);font:inherit;outline:0;
 box-shadow:inset 0 1px 3px rgba(0,0,0,.25),0 1px 0 rgba(255,255,255,.2)}
.card input[type=text]:focus,.card input[type=password]:focus{border-color:var(--a1);box-shadow:0 0 0 3px rgba(255,255,255,.12)}
.card input::placeholder{color:var(--mut);opacity:.7}
.seg{position:relative;flex:none;display:grid;grid-auto-flow:column;grid-auto-columns:1fr;padding:.25rem;border-radius:999px;background:var(--cp);border:1px solid rgba(255,255,255,.14);box-shadow:inset 0 1px 3px rgba(0,0,0,.25)}
.seg-ind{position:absolute;top:.25rem;bottom:.25rem;left:0;width:0;border-radius:999px;pointer-events:none;
 background:linear-gradient(135deg,rgba(255,255,255,.42),rgba(255,255,255,.16));box-shadow:inset 0 1px 1px rgba(255,255,255,.7),inset 0 -1px 2px rgba(255,255,255,.15),0 6px 16px -6px rgba(0,0,0,.55);
 transition:transform .5s cubic-bezier(.34,1.35,.5,1),width .5s cubic-bezier(.34,1.35,.5,1)}
[data-theme=light] .seg-ind{background:#fff}
.seg button{position:relative;z-index:1;border:0;background:transparent;padding:.55rem .3rem;border-radius:999px;color:var(--mut);transition:color .25s;font-size:.9rem;white-space:nowrap}
.seg button.on{color:var(--tx);font-weight:600}
.sheet-body{flex:1;min-height:0;overflow:auto;padding:.1rem .1rem 1.8rem;-webkit-mask-image:linear-gradient(#000 calc(100% - 1.6rem),transparent);mask-image:linear-gradient(#000 calc(100% - 1.6rem),transparent)}
.pane{display:grid;gap:.9rem;align-content:start}
.sheet-foot{flex:none;display:flex;gap:.5rem;align-items:center;flex-wrap:wrap}
.sheet-foot .hint{flex:1 1 9rem;text-align:right}
.sheet-foot.noreset #bResetTab{display:none}
.grp{display:grid;border-radius:1.4rem;background:rgba(255,255,255,.07);border:1px solid rgba(255,255,255,.12);box-shadow:inset 0 1px 1px rgba(255,255,255,.12)}
[data-theme=light] .grp{background:rgba(255,255,255,.55)}
.grp>.it{padding:.8rem 1rem;display:grid;gap:.6rem}
.grp>.it+.it{border-top:1px solid rgba(255,255,255,.09)}
.it .top{display:flex;justify-content:space-between;align-items:center;gap:1rem;font-size:.92rem}
.it .top b{font-weight:500;color:var(--mut);font-variant-numeric:tabular-nums}
.it small{display:block;color:var(--mut);font-size:.78rem;line-height:1.4;margin-top:.15rem}
.it input[type=range]{width:100%}
.it input[type=range]::-webkit-slider-thumb{width:1.7rem;height:1.15rem;border-radius:99px;transition:transform .25s cubic-bezier(.34,1.56,.64,1),background .2s}
.it input[type=range]:active::-webkit-slider-thumb{transform:scale(1.18);background:radial-gradient(circle at 35% 28%,rgba(255,255,255,.95),rgba(255,255,255,.55))}
.chips{display:flex;flex-wrap:wrap;gap:.5rem}
.chip{padding:.5rem 1rem;border-radius:999px;border:1px solid var(--gbd);background:linear-gradient(135deg,rgba(255,255,255,.2),rgba(255,255,255,.06));color:var(--tx);font-size:.88rem;transition:.2s;
 box-shadow:inset 0 1px 1px rgba(255,255,255,.5)}
.chip:hover{transform:translateY(-1px)}
.chip:active{transform:scale(.95)}
.chip.on{background:linear-gradient(135deg,var(--a1),var(--a2));color:#fff;border-color:transparent;box-shadow:inset 0 1px 1px rgba(255,255,255,.55)}
.cb:active,.ghost:active{transform:scale(.92)}
.tgrid{display:grid;grid-template-columns:repeat(4,1fr);gap:.9rem .6rem;padding:.2rem 0}
.th{display:grid;gap:.4rem;justify-items:center;background:none;border:0;font-size:.76rem;color:var(--mut);transition:.2s}
.th i{width:3.6rem;height:3.6rem;border-radius:1.1rem;display:block;border:2px solid rgba(255,255,255,.25);box-shadow:inset 0 1px 2px rgba(255,255,255,.6),0 6px 16px -6px rgba(0,0,0,.6);transition:.2s}
.th:hover i{transform:scale(1.07)}
.th.on{color:var(--tx);font-weight:600}
.th.on i{border-color:#fff;box-shadow:0 0 0 3px var(--a1),0 6px 20px -4px var(--a1)}
.switch{position:relative;width:3.5rem;height:2.1rem;flex:none;display:block}
.switch input{position:absolute;inset:0;width:100%;height:100%;opacity:0;cursor:pointer;z-index:1;margin:0}
.switch span{position:absolute;inset:0;border-radius:99px;background:rgba(120,120,128,.36);border:1px solid rgba(255,255,255,.18);transition:background .3s;box-shadow:inset 0 1px 3px rgba(0,0,0,.35)}
.switch span::after{content:"";position:absolute;left:.2rem;top:.18rem;width:1.7rem;height:1.7rem;border-radius:99px;background:linear-gradient(180deg,#fff,rgba(255,255,255,.82));
 box-shadow:0 3px 8px rgba(0,0,0,.35),inset 0 1px 1px #fff;transition:transform .45s cubic-bezier(.34,1.5,.5,1),width .3s cubic-bezier(.34,1.5,.5,1),background .2s}
.switch input:checked+span{background:linear-gradient(135deg,var(--a1),var(--a2))}
.switch input:checked+span::after{transform:translateX(1.34rem)}
.switch input:active+span::after{width:2.2rem;background:linear-gradient(180deg,rgba(255,255,255,.92),rgba(255,255,255,.62))}
.switch input:checked:active+span::after{transform:translateX(.84rem)}
.hint{font-size:.8rem;color:var(--mut);line-height:1.45}
#cfgMsg{font-size:.85rem;min-height:1.1rem}
#dupBox a{color:var(--a1)}#dupBox p{font-size:.88rem;margin:.15rem 0}
body.playing #cover{animation:float 6s ease-in-out infinite}
@keyframes float{0%,100%{translate:0 0}50%{translate:0 -.5rem}}
body.mini #queue,body.mini .tools button:not(#bMini):not(.wc),body.mini #scLink{display:none}
body.mini #app{grid-template-columns:1fr;padding:.6rem .8rem;gap:.2rem}
body.mini #player{grid-template-columns:5.6rem 1fr;gap:.9rem}
body.mini #meta{padding:.6rem .9rem;border-radius:1.2rem}
body.mini #title{font-size:1rem;-webkit-line-clamp:1}body.mini #artist{font-size:.85rem}
body.mini #meta{gap:.35rem}body.mini .cb{width:2.4rem;height:2.4rem;font-size:.95rem}
body.mini #bPlay{width:2.9rem;height:2.9rem}body.mini .vol{min-width:6rem}
body.mini header{position:absolute;right:.5rem;top:.3rem;z-index:3}
@media(max-width:820px){.tgrid{grid-template-columns:repeat(3,1fr)}}
.ghost,.cb,.chip,.seg button{display:inline-flex;align-items:center;justify-content:center;text-align:center;line-height:1;gap:.45rem}
.cb{padding:0}
.cb svg,.ghost svg{width:1.2rem;height:1.2rem;fill:currentColor;display:block;flex:none;pointer-events:none}
#bPlay svg{width:1.7rem;height:1.7rem}
.vol .cb svg{width:1.1rem;height:1.1rem}
#orb{text-align:center;line-height:1}
#lnkMsg{word-break:break-all}
#frame{display:none;position:fixed;inset:0;border-radius:22px;pointer-events:none;z-index:15;
 box-shadow:inset 0 0 0 1px rgba(255,255,255,.13),inset 0 0 60px rgba(255,255,255,.035)}
body.nobar #frame{display:block}body.fs #frame{display:none}body.max #frame{border-radius:0}
/* ===== адаптивность, пульт и ручки размера ===== */
.cb{flex:none}
.vol input{min-width:3.5rem}
body.mini #player{--cv:5.6rem}
#bQ{display:none}
#grips{display:none}
body.nobar:not(.fs):not(.max) #grips{display:block}
#grips i{position:fixed;z-index:30;touch-action:none}
#grips [data-e=n]{left:26px;right:26px;top:0;height:6px;cursor:ns-resize}
#grips [data-e=s]{left:26px;right:26px;bottom:0;height:6px;cursor:ns-resize}
#grips [data-e=w]{top:26px;bottom:26px;left:0;width:6px;cursor:ew-resize}
#grips [data-e=e]{top:26px;bottom:26px;right:0;width:6px;cursor:ew-resize}
#grips [data-e=nw]{left:0;top:0;width:26px;height:26px;cursor:nwse-resize}
#grips [data-e=se]{right:0;bottom:0;width:26px;height:26px;cursor:nwse-resize}
#grips [data-e=ne]{right:0;top:0;width:26px;height:26px;cursor:nesw-resize}
#grips [data-e=sw]{left:0;bottom:0;width:26px;height:26px;cursor:nesw-resize}
@media(max-width:760px){
 #app{grid-template-columns:minmax(0,1fr)}
 body:not(.mini) #queue{display:none}
 body.hasq:not(.mini) #bQ{display:inline-flex}
 body.showq:not(.mini) #queue:not([hidden]){display:flex;position:fixed;right:.8rem;top:3.8rem;bottom:.8rem;width:min(20rem,calc(100vw - 1.6rem));z-index:6;background-color:rgba(var(--shc),.55)}
 body:not(.mini) #player{grid-template-columns:minmax(0,1fr);justify-items:center;align-content:center;gap:clamp(.6rem,2vh,1.2rem);--cv:clamp(5rem,min(18rem,60vw,100vh - 24rem),40rem)}
 body:not(.mini) #meta{width:100%}
}
@media(max-width:480px){
 #controls{gap:.3rem}
 #controls>.cb{width:2.4rem;height:2.4rem}
 #controls>#bPlay{width:3.2rem;height:3.2rem}
}
@media(max-height:560px){
 body:not(.mini) #meta{gap:.55rem;padding:.8rem 1.1rem;border-radius:1.4rem}
 body:not(.mini) #title{font-size:clamp(1.1rem,2.4vw,1.5rem);-webkit-line-clamp:2}
 body:not(.mini) #artist{font-size:.95rem}
 #scLink{display:none}
 .vol{flex:1 1 7rem;margin-top:0}
 #controls>.cb{width:2.5rem;height:2.5rem}
 #controls>#bPlay{width:3.1rem;height:3.1rem}
}
@media(max-width:760px) and (max-height:620px){body:not(.mini) #cover{display:none}}
@media(max-height:400px){body:not(.mini) #artist{display:none}}

</style></head>
<body>
<svg id="lgSvg" width="0" height="0" style="position:absolute;pointer-events:none" aria-hidden="true"><defs id="lgDefs"></defs></svg>
<div id="grips"><i data-e="n"></i><i data-e="s"></i><i data-e="w"></i><i data-e="e"></i><i data-e="nw"></i><i data-e="ne"></i><i data-e="sw"></i><i data-e="se"></i></div>
<div id="frame"></div>
<div id="bg"></div><div id="mesh"><i></i><i></i><i></i></div><div id="stars"></div><div id="shade"></div><canvas id="viz"></canvas>
<div id="app">
 <header id="hd">
  <div class="tools">
   <button id="bWave" class="ghost" title="Собрать новую волну" hidden>Новая волна</button>
   <button id="bQ" class="ghost" title="Очередь"></button>
   <button id="bMini" class="ghost" title="Мини-виджет">▭</button>
   <button id="bFull" class="ghost" title="Во весь экран">⛶</button>
   <button id="bSet" class="ghost" title="Настройки">⚙</button>
   <button id="wMin" class="ghost wc" title="Свернуть">–</button><button id="wMax" class="ghost wc" title="Развернуть">▢</button><button id="wClose" class="ghost wc" title="Закрыть">✕</button>
  </div>
 </header>
 <section id="hero">
  <div id="heroGreet"></div>
  <div class="orbwrap"><button id="orb" title="Запустить Мою волну"><span class="o-in"><i class="o-spin"></i><i class="o-b o-b1"></i><i class="o-b o-b2"></i><i class="o-b o-b3"></i><i class="o-gloss"></i></span><span class="o-lbl"><span class="o-play"></span><b class="o-t">Запустить</b></span></button></div>
  <div id="heroHead"><h1 id="heroTitle">Моя волна</h1><p id="heroSub">Бесконечный поток новой музыки, собранный из твоих лайков</p></div>
  <div id="heroChips"><span class="hc" id="hcLikes">♥ 0 лайков</span><span class="hc">40 новых треков за раз</span><span class="hc">Пробел — пауза</span></div>
  <p id="heroNote"></p>
 </section>
 <section id="player" hidden>
  <div id="cover"></div>
  <div id="meta">
   <div><div id="title"></div><div id="artist"></div></div>
   <a id="scLink" target="_blank" rel="noopener">Открыть на SoundCloud</a>
   <div class="row"><span class="time" id="tCur">0:00</span><input type="range" id="seek" min="0" max="1000" value="0"><span class="time" id="tTot">0:00</span></div>
   <div id="controls">
    <button class="cb" id="bPrev" title="Назад (P)">⏮</button>
    <button class="cb" id="bBack" title="-10 сек (←)">⟲</button>
    <button class="cb" id="bPlay" title="Пауза / играть (пробел)">▶</button>
    <button class="cb" id="bFwd" title="+10 сек (→)">⟳</button>
    <button class="cb" id="bNext" title="Дальше (N)">⏭</button>
    <div class="vol"><button class="cb" id="bMute" title="Звук (M)">🔊</button><input type="range" id="vol" min="0" max="100" value="80"><button class="cb" id="bLike" title="Лайк (L)">♡</button></div>
   </div>
  </div>
 </section>
 <aside id="queue" hidden><h3>Очередь</h3><ol id="list"></ol></aside>
</div>
<iframe id="sc" allow="autoplay" title="SoundCloud player"></iframe>
<div id="toast"></div>

<div class="modal" id="mSet" hidden><div class="card sheet" role="dialog" aria-label="Настройки">
 <div class="sheet-head"><h2>Настройки</h2><span class="saved" id="saved">Сохранено</span><button class="cb" id="bClose" title="Закрыть (Esc)"></button></div>
 <div class="seg" id="tabs"><i class="seg-ind" id="segInd"></i><button data-tab="t">Оформление</button><button data-tab="g">Стекло</button><button data-tab="w">Окно</button><button data-tab="a">Аккаунт</button></div>

 <div class="sheet-body" id="sheetBody">

  <div class="pane" data-pane="t">
   <h4>Цветовая тема</h4>
   <div class="grp"><div class="it"><div class="tgrid" id="tgrid"></div></div></div>
   <h4>Фон</h4>
   <div class="grp" data-ctl="dim,bgb">
    <div class="it"><div class="chips">
     <button class="chip" data-bg="cover">Обложка трека</button><button class="chip" data-bg="mesh">Живой градиент</button>
     <button class="chip" data-bg="stars">Звёзды</button><button class="chip" data-bg="custom">Своя картинка</button><button class="chip" data-bg="solid">Однотонный</button>
    </div><div class="chips"><button class="chip" id="bPick">Выбрать картинку…</button><button class="chip" id="bBgDel">Убрать свою картинку</button></div>
    <input type="file" id="fileBg" accept="image/*" hidden></div>
   </div>
   <h4>Эффект под музыку</h4>
   <div class="grp"><div class="it"><div class="chips">
    <button class="chip" data-viz="bars">Столбики</button><button class="chip" data-viz="ring">Кольцо</button>
    <button class="chip" data-viz="wave">Волны</button><button class="chip" data-viz="particles">Частицы</button><button class="chip" data-viz="off">Выкл</button>
   </div></div></div>
  </div>

  <div class="pane" data-pane="g" hidden>
   <h4>Готовые стили</h4>
   <div class="grp"><div class="it"><div class="chips" id="presets"></div>
    <small>«Liquid Glass» — прозрачное стекло с линзой по краям, как в iOS 26. Всё можно подкрутить ниже.</small></div></div>
   <h4>Материал</h4>
   <div class="grp" data-ctl="glass,panel,sat,spec,glow"></div>
   <h4>Жидкая линза</h4>
   <div class="grp" data-ctl="refract,refrStr,bezel,disp"></div>
  </div>

  <div class="pane" data-pane="w" hidden>
   <h4>Окно</h4>
   <div class="grp" data-ctl="opacity,scale"></div>
   <h4>Поведение</h4>
   <div class="grp" data-ctl="hideBar,top,remember,mini"></div>
   <h4>Размер</h4>
   <div class="grp"><div class="it"><div class="chips">
    <button class="chip" data-w="460" data-h="250">Мини</button><button class="chip" data-w="900" data-h="600">Средний</button>
    <button class="chip" data-w="1100" data-h="720">Обычный</button><button class="chip" data-w="1500" data-h="900">Большой</button>
    <button class="chip" id="bCenter">По центру</button></div>
    <small>Размер и положение окна запоминаются сами, если включено «Запоминать». Если размер не меняется, используй ⛶ (весь экран) или масштаб.</small></div></div>
   <h4>Дополнительно</h4>
   <div class="grp" data-ctl="cropAdj"></div>
  </div>

  <div class="pane" data-pane="a" hidden>
   <h4>Аккаунт SoundCloud</h4>
   <div class="grp">
    <div class="it"><label class="f">client_id<input type="text" id="inCid" autocomplete="off"></label></div>
    <div class="it"><label class="f">OAuth токен<input type="password" id="inTok" autocomplete="off" placeholder="вставь токен"></label></div>
    <div class="it"><div class="chips"><button class="chip on" id="bSave">Сохранить и проверить</button><button class="chip" id="bLogout">Выйти из аккаунта</button></div>
     <div id="cfgMsg"></div>
     <small>Данные сохраняются один раз и подхватываются при каждом запуске, вводить их заново не нужно.</small></div>
   </div>
   <h4>Запуск</h4>
   <div class="grp"><div class="it"><div class="chips"><button class="chip" id="bShort">Ярлык на рабочий стол</button></div>
    <small id="lnkMsg"></small>
    <small>Ярлык создаётся сам при первом запуске. Если удалил его или переместил файл приложения, нажми кнопку, чтобы создать заново.</small></div></div>
   <p class="hint">Визуальные эффекты имитируют ритм и не реагируют на настоящий звук: встроенный плеер SoundCloud не отдаёт аудио для анализа.</p>
  </div>

 </div>

 <div class="sheet-foot" id="foot"><button class="chip" id="bResetTab">Сбросить раздел</button><button class="chip" id="bResetAll">Сбросить всё</button>
  <span class="hint">Всё сохраняется само. Двойной клик по ползунку — вернуть как было.</span></div>
</div></div>

<script src="https://w.soundcloud.com/player/api.js"></script>
<script>
const KEY="__KEY__";
const $=s=>document.querySelector(s);
const E=(t,c,x)=>{const e=document.createElement(t);if(c)e.className=c;if(x!==undefined)e.textContent=x;return e;};
async function api(path,body){
  const o={headers:{"X-Key":KEY,"Content-Type":"application/json"}};
  if(body!==undefined){o.method="POST";o.body=JSON.stringify(body);}
  const r=await fetch(path,o);let j={};try{j=await r.json();}catch(e){}
  if(!r.ok)throw new Error(j.error||("Ошибка "+r.status));
  return j;
}
const PRE=[
 ["ios","Liquid Glass",{glass:14,panel:42,sat:190,spec:85,refract:1,refrStr:38,bezel:26,disp:18}],
 ["clear","Прозрачное",{glass:5,panel:20,sat:160,spec:95,refract:1,refrStr:48,bezel:30,disp:28}],
 ["frost","Матовое",{glass:34,panel:58,sat:170,spec:55,refract:0,refrStr:38,bezel:26,disp:18}],
 ["classic","Классика",{glass:24,panel:60,sat:190,spec:50,refract:0,refrStr:38,bezel:26,disp:18}]];
const DEF=Object.assign({theme:"neon",viz:"bars",bg:"cover",scale:100,volume:80,dim:35,bgb:70,opacity:88,hideBar:1,cropAdj:0,glow:35,top:0,remember:1,mini:0,tab:"t",v:3},PRE[0][2]);
const CTL={
 dim:{t:"r",l:"Затемнение фона",min:0,max:90,u:"%"},
 bgb:{t:"r",l:"Размытие фона",min:0,max:120,u:"px"},
 glass:{t:"r",l:"Размытие стекла",min:0,max:40,u:"px"},
 panel:{t:"r",l:"Плотность стекла",d:"Чем меньше, тем прозрачнее панели",min:0,max:100,u:"%"},
 sat:{t:"r",l:"Насыщенность",min:100,max:250,step:5,u:"%"},
 spec:{t:"r",l:"Блеск краёв",min:0,max:100,u:"%"},
 glow:{t:"r",l:"Блик за курсором",d:"Подсветка стекла под указателем. 0 — выключено",min:0,max:100,u:"%"},
 refract:{t:"s",l:"Жидкое преломление",d:"Края панелей работают как линза и искажают фон. Edge и Chrome"},
 refrStr:{t:"r",l:"Сила преломления",min:0,max:90,u:"px"},
 bezel:{t:"r",l:"Ширина линзы",min:8,max:60,u:"px"},
 disp:{t:"r",l:"Радужная кромка",d:"Лёгкое цветовое расслоение на краях",min:0,max:100,u:"%"},
 opacity:{t:"r",l:"Прозрачность всего окна",d:"Сквозь окно видно рабочий стол и другие окна",min:30,max:100,u:"%"},
 scale:{t:"r",l:"Масштаб интерфейса",min:60,max:160,step:5,u:"%"},
 hideBar:{t:"s",l:"Убрать строку заголовка",d:"Окно двигается за верхнюю часть, кнопки окна справа вверху"},
 top:{t:"s",l:"Поверх всех окон",d:"Плеер не прячется за другими программами"},
 remember:{t:"s",l:"Запоминать размер и положение",d:"Окно откроется там же и таким же"},
 mini:{t:"s",l:"Мини-режим",d:"Компактный плеер"},
 cropAdj:{t:"r",l:"Ручная подгонка обрезки",d:"Нужна, только если сверху осталась полоса. Обычно 0",min:-30,max:30,u:"px"}};
const RESET={t:["theme","bg","dim","bgb","viz"],g:["glass","panel","sat","spec","glow","refract","refrStr","bezel","disp"],w:["opacity","scale","hideBar","top","remember","mini","cropAdj"]};
const ctl={},APPLIED={};
let P=Object.assign({},DEF);
const IC={
 prev:'<path d="M6 5h2.2v14H6zM19 5.5v13L9.5 12z"/>',
 next:'<path d="M15.8 5H18v14h-2.2zM5 5.5v13L14.5 12z"/>',
 play:'<path d="M8 5.2v13.6L19 12z"/>',
 pause:'<path d="M7 5h3.8v14H7zM13.2 5H17v14h-3.8z"/>',
 back:'<path d="M12 5V2L7 6l5 4V7a5 5 0 1 1-5 5H5a7 7 0 1 0 7-7z"/>',
 fwd:'<path d="M12 5V2l5 4-5 4V7a5 5 0 1 0 5 5h2a7 7 0 1 1-7-7z"/>',
 vol:'<path d="M4 9.5v5h3.5l4.5 3.8V5.7L7.5 9.5z"/><path d="M15 9a4 4 0 0 1 0 6M17.4 6.6a7.5 7.5 0 0 1 0 10.8" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/>',
 vol1:'<path d="M4 9.5v5h3.5l4.5 3.8V5.7L7.5 9.5z"/><path d="M15 9a4 4 0 0 1 0 6" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/>',
 mute:'<path d="M4 9.5v5h3.5l4.5 3.8V5.7L7.5 9.5z"/><path d="M15.5 9.5l5 5m0-5l-5 5" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round"/>',
 heart:'<path d="M12 20.5l-1.2-1.1C6 15.2 3 12.5 3 9.2 3 6.6 5 4.7 7.5 4.7c1.5 0 3 .7 4.5 1.9 1.5-1.2 3-1.9 4.5-1.9 2.5 0 4.5 1.9 4.5 4.5 0 3.3-3 6-7.8 10.2z" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linejoin="round"/>',
 heartOn:'<path d="M12 20.5l-1.2-1.1C6 15.2 3 12.5 3 9.2 3 6.6 5 4.7 7.5 4.7c1.5 0 3 .7 4.5 1.9 1.5-1.2 3-1.9 4.5-1.9 2.5 0 4.5 1.9 4.5 4.5 0 3.3-3 6-7.8 10.2z"/>',
 list:'<path d="M5 7h14M5 12h14M5 17h9" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"/>',
 min:'<path d="M6.5 12h11" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"/>',
 max:'<rect x="6.5" y="6.5" width="11" height="11" rx="2.5" fill="none" stroke="currentColor" stroke-width="1.8"/>',
 close:'<path d="M6.5 6.5l11 11m0-11l-11 11" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"/>',
 mini:'<rect x="4" y="8" width="16" height="8" rx="2.5" fill="none" stroke="currentColor" stroke-width="1.8"/>',
 full:'<path d="M5 9V5h4M15 5h4v4M19 15v4h-4M9 19H5v-4" fill="none" stroke="currentColor" stroke-width="1.8" stroke-linecap="round" stroke-linejoin="round"/>',
 gear:'<path d="M19.14 12.94c.04-.3.06-.61.06-.94 0-.32-.02-.64-.07-.94l2.03-1.58a.49.49 0 0 0 .12-.61l-1.92-3.32a.488.488 0 0 0-.59-.22l-2.39.96c-.5-.38-1.03-.7-1.62-.94l-.36-2.54a.484.484 0 0 0-.48-.41h-3.84c-.24 0-.43.17-.47.41l-.36 2.54c-.59.24-1.13.57-1.62.94l-2.39-.96c-.22-.08-.47 0-.59.22L2.74 8.87c-.12.21-.08.47.12.61l2.03 1.58c-.05.3-.09.63-.09.94s.02.64.07.94l-2.03 1.58a.49.49 0 0 0-.12.61l1.92 3.32c.12.22.37.29.59.22l2.39-.96c.5.38 1.03.7 1.62.94l.36 2.54c.05.24.24.41.48.41h3.84c.24 0 .44-.17.47-.41l.36-2.54c.59-.24 1.13-.56 1.62-.94l2.39.96c.22.08.47 0 .59-.22l1.92-3.32c.12-.22.07-.47-.12-.61l-2.01-1.58zM12 15.6c-1.98 0-3.6-1.62-3.6-3.6s1.62-3.6 3.6-3.6 3.6 1.62 3.6 3.6-1.62 3.6-3.6 3.6z"/>'
};
function ic(n){return '<svg viewBox="0 0 24 24" aria-hidden="true">'+IC[n]+'</svg>';}
let customBg="";
const THEMES=[["neon","Неон","#220b46","#b44cff","#ff3d9a"],["yandex","Жёлтая","#1d1b12","#ffdb4d","#ff6a2b"],["vk","Синяя","#10305c","#4a90ff","#2fd0ff"],["aurora","Аврора","#08303a","#3dffb0","#4d8dff"],["sunset","Закат","#4a1424","#ff8a3d","#ff3d6e"],["ocean","Океан","#06394d","#22d3ee","#3b82f6"],["rose","Роза","#4a1636","#ff7eb6","#ffb86b"],["forest","Лес","#123420","#7cff6b","#2dd4a7"],["cyber","Кибер","#0b1020","#00e68a","#ff2bd6"],["midnight","Полночь","#141c4a","#f5b83d","#6c7bff"],["mono","Графит","#2a2a30","#8d95aa","#cfd3de"],["light","Светлая","#dfe2f4","#6a5cff","#ff5c9a"]];
let liked=new Set(),syncWarned=false,pfLen=-1,Q=[],idx=-1,playing=false,widget=null,pos=0,seeking=false,busy=false,lastVol=80,configured=false;
let C1="#b44cff",C2="#ff3d9a",saveT=null,toastT=null,winOK=false,winT=null,dg=null;
function win(op,value){return api("/api/win",{title:document.title,op:op,value:value}).catch(()=>{});}
function cropVal(){
  const d=window.devicePixelRatio||1;
  return {on:winOK&&!!P.hideBar&&!document.fullscreenElement,vw:Math.round(innerWidth*d),vh:Math.round(innerHeight*d),adj:+P.cropAdj||0,rad:Math.round(22*d)};
}
let winBusy=false,winAgain=false;
function applyWin(){if(!winOK||winT)return;winT=setTimeout(()=>{winT=null;runWin();},35);}
function runWin(){
  if(winBusy){winAgain=true;return;}winBusy=true;
  document.body.classList.toggle("fs",!!document.fullscreenElement);
  document.body.classList.toggle("max",outerWidth>=screen.availWidth-2&&outerHeight>=screen.availHeight-2);
  const jobs=[win("crop",cropVal())];
  if(APPLIED.op!==P.opacity){APPLIED.op=P.opacity;jobs.push(win("opacity",P.opacity));}
  Promise.all(jobs).finally(()=>{winBusy=false;if(winAgain){winAgain=false;runWin();}});
}
let dirty=false,savedT=null;
function flashSaved(){const e=$("#saved");e.classList.add("on");clearTimeout(savedT);savedT=setTimeout(()=>e.classList.remove("on"),1400);}
function savePrefs(){dirty=true;clearTimeout(saveT);saveT=setTimeout(()=>flushPrefs(false),250);}
async function flushPrefs(unload){
  if(!dirty)return;dirty=false;clearTimeout(saveT);
  try{
    if(unload){fetch("/api/prefs",{method:"POST",keepalive:true,headers:{"X-Key":KEY,"Content-Type":"application/json"},body:JSON.stringify(P)});return;}
    await api("/api/prefs",P);flashSaved();
  }catch(e){dirty=true;toast("Не удалось сохранить настройки: "+e.message,true);}
}
function setP(k,v){P[k]=v;applyPrefs();savePrefs();}
function fillRange(el){const mn=+el.min||0,mx=+el.max||100;el.style.setProperty("--p",((el.value-mn)/(mx-mn)*100)+"%");}
function paintBg(){
  let u="";
  if(P.bg==="cover"&&Q[idx])u=artUrl(Q[idx]);else if(P.bg==="custom")u=customBg;
  $("#bg").style.backgroundImage=u?'url("'+u.replace(/"/g,"%22")+'")':"none";
}
function sideFx(){
  const A=APPLIED;
  if(A.top!==P.top){A.top=P.top;if(winOK)win("top",!!P.top);}
  if(A.mini!==P.mini){
    const first=A.mini===undefined;A.mini=P.mini;
    document.body.classList.toggle("mini",!!P.mini);
    if(!first){
      if(P.mini){if(outerWidth>500){P.nw=outerWidth;P.nh=outerHeight;}setWindow(460,250);}
      else setWindow(P.nw||1100,P.nh||720);
    }
  }
}
function applyPrefs(){
  const r=document.documentElement;r.dataset.theme=P.theme;r.style.fontSize=(16*P.scale/100)+"px";
  r.style.setProperty("--gb",P.glass+"px");r.style.setProperty("--dim",P.dim/100);r.style.setProperty("--bgb",P.bgb+"px");
  r.style.setProperty("--sat",(P.sat/100).toFixed(2));r.style.setProperty("--spec",(P.spec/100).toFixed(2));r.style.setProperty("--sheen",((P.glow==null?35:P.glow)/100).toFixed(2));
  {const k=P.panel/100,L=P.theme==="light";
   r.style.setProperty("--g1","rgba(255,255,255,"+((L?1.1:.34)*k).toFixed(3)+")");
   r.style.setProperty("--g2","rgba(255,255,255,"+((L?.5:.083)*k).toFixed(3)+")");
   r.style.setProperty("--hl",(.43*k).toFixed(3));}
  document.body.dataset.bg=P.bg;document.body.classList.toggle("nobar",!!P.hideBar&&winOK);
  const cs=getComputedStyle(r);C1=cs.getPropertyValue("--a1").trim();C2=cs.getPropertyValue("--a2").trim();
  $("#tc").content=cs.getPropertyValue("--bg1").trim()||"#0b0620";
  document.querySelectorAll(".th").forEach(b=>b.classList.toggle("on",b.dataset.themeBtn===P.theme));
  document.querySelectorAll(".chip[data-viz]").forEach(b=>b.classList.toggle("on",b.dataset.viz===P.viz));
  document.querySelectorAll(".chip[data-bg]").forEach(b=>b.classList.toggle("on",b.dataset.bg===P.bg));
  document.querySelectorAll(".chip[data-pre]").forEach(b=>{const v=PRE.find(x=>x[0]===b.dataset.pre)[2];b.classList.toggle("on",Object.keys(v).every(k=>P[k]===v[k]));});
  for(const k in ctl){const o=ctl[k];
    if(o.c.t==="r"){o.inp.value=P[k];fillRange(o.inp);o.val.textContent=P[k]+(o.c.u||"");}
    else o.inp.checked=!!P[k];}
  paintBg();sideFx();lensAll();applyWin();
}
function buildCtl(){
  document.querySelectorAll("[data-ctl]").forEach(g=>g.dataset.ctl.split(",").forEach(k=>{
    const c=CTL[k],it=E("div","it");
    if(c.t==="r"){
      const top=E("div","top"),val=E("b"),inp=E("input");
      top.append(E("span","",c.l),val);
      inp.type="range";inp.min=c.min;inp.max=c.max;inp.step=c.step||1;
      it.append(top,inp);if(c.d)it.append(E("small","",c.d));
      inp.oninput=()=>setP(k,+inp.value);inp.ondblclick=()=>setP(k,DEF[k]);
      ctl[k]={c,inp,val};
    }else{
      const row=E("div","top"),box=E("div"),lb=E("label","switch"),inp=E("input");
      box.append(E("span","",c.l));if(c.d)box.append(E("small","",c.d));
      inp.type="checkbox";lb.append(inp,E("span"));row.append(box,lb);it.append(row);
      inp.onchange=()=>setP(k,inp.checked?1:0);
      ctl[k]={c,inp};
    }
    g.append(it);
  }));
}
function moveInd(){
  const b=document.querySelector("#tabs button.on"),i=$("#segInd");
  if(!b||!b.offsetWidth)return;
  i.style.width=b.offsetWidth+"px";i.style.transform="translateX("+b.offsetLeft+"px)";
}
function openSettings(tab){
  tab=tab||P.tab||"t";if(!document.querySelector('.pane[data-pane="'+tab+'"]'))tab="t";
  if(P.tab!==tab){P.tab=tab;savePrefs();}
  document.querySelectorAll("#tabs button").forEach(x=>x.classList.toggle("on",x.dataset.tab===tab));
  document.querySelectorAll(".pane").forEach(p=>{p.hidden=p.dataset.pane!==tab;});
  $("#sheetBody").scrollTop=0;$("#foot").classList.toggle("noreset",tab==="a");
  openModal("#mSet");requestAnimationFrame(moveInd);
}
function toast(m,err){const t=$("#toast");t.textContent=m;t.className="show"+(err?" err":"");clearTimeout(toastT);toastT=setTimeout(()=>{t.className="";},4200);}
function fmt(ms){const s=Math.max(0,Math.floor(ms/1000));return Math.floor(s/60)+":"+String(s%60).padStart(2,"0");}
function artUrl(t){return t.art?t.art.replace("-large","-t500x500"):"";}
function setSeek(v){const s=$("#seek");s.value=v;s.style.setProperty("--p",(v/10)+"%");}
function paintLike(){
  const t=Q[idx],on=!!(t&&liked.has(t.id)),b=$("#bLike");
  b.innerHTML=ic(on?"heartOn":"heart");b.classList.toggle("liked",on);paintHero();
  document.querySelectorAll("#list li").forEach((li,k)=>li.classList.toggle("liked",!!(Q[k]&&liked.has(Q[k].id))));
}
async function like(){
  const t=Q[idx];if(!t)return;
  const on=!liked.has(t.id);
  if(on)liked.add(t.id);else liked.delete(t.id);paintLike();
  try{
    const j=await api("/api/like",{track:t,on:on});
    if(j.synced===true)toast(on?"Лайк поставлен и в SoundCloud":"Лайк снят и в SoundCloud");
    else if(!syncWarned){syncWarned=true;toast("Лайк сохранён в приложении и учтётся в волне. В SoundCloud не засчитался: "+(j.note||"нет ответа")+".",true);}
    else toast(on?"Лайк сохранён в приложении":"Лайк снят");
  }catch(e){
    if(on)liked.delete(t.id);else liked.add(t.id);paintLike();toast(e.message,true);
  }
}
function setBusy(b){$("#orb").classList.toggle("busy",b);const t=$("#orb .o-t");if(t)t.textContent=b?"Собираю…":"Запустить";}
function paintHero(){const e=$("#hcLikes");if(!e)return;const n=liked.size,a=n%10,b=n%100;
  e.textContent="♥ "+n+" "+((a===1&&b!==11)?"лайк":(a>=2&&a<=4&&(b<10||b>=20))?"лайка":"лайков");}
function greet(name){const h=new Date().getHours(),g=h<5?"Доброй ночи":h<12?"Доброе утро":h<18?"Добрый день":"Добрый вечер";return g+(name?", "+name:"")+"!";}

/* ---------- плеер ---------- */
function embed(u){return "https://w.soundcloud.com/player/?url="+encodeURIComponent(u)+"&auto_play=true&visual=false&show_comments=false&hide_related=true";}
function setPlaying(p){
  playing=p;document.body.classList.toggle("playing",p);$("#bPlay").innerHTML=ic(p?"pause":"play");
  if("mediaSession" in navigator)navigator.mediaSession.playbackState=p?"playing":"paused";
}
function hook(){
  const Ev=SC.Widget.Events;
  [Ev.PLAY,Ev.PAUSE,Ev.FINISH,Ev.PLAY_PROGRESS,Ev.ERROR].forEach(e=>widget.unbind(e));
  widget.bind(Ev.PLAY,()=>setPlaying(true));
  widget.bind(Ev.PAUSE,()=>setPlaying(false));
  widget.bind(Ev.FINISH,()=>next());
  widget.bind(Ev.PLAY_PROGRESS,e=>{
    pos=e.currentPosition;
    if(!seeking){const d=Q[idx]?Q[idx].dur:0;if(d){setSeek(pos/d*1000);$("#tCur").textContent=fmt(pos);}}
  });
  widget.bind(Ev.ERROR,()=>{toast("Трек не удалось проиграть, включаю следующий",true);setTimeout(next,900);});
}
function showTrack(t){
  $("#hero").hidden=true;$("#player").hidden=false;document.body.classList.add("hasq");$("#queue").hidden=false;$("#bWave").hidden=false;
  $("#title").textContent=t.title;$("#artist").textContent=t.artist;
  const a=artUrl(t).replace(/"/g,"%22");
  $("#cover").style.backgroundImage=a?'url("'+a+'")':"";
  paintBg();
  $("#scLink").href=t.url;document.title=t.artist+" — "+t.title;
  document.querySelectorAll("#list li").forEach((li,k)=>li.classList.toggle("cur",k===idx));
  const cur=$("#list li.cur");if(cur)cur.scrollIntoView({block:"nearest"});
  $("#tTot").textContent=fmt(t.dur);$("#tCur").textContent="0:00";setSeek(0);pos=0;
  paintLike();
  if("mediaSession" in navigator){
    try{navigator.mediaSession.metadata=new MediaMetadata({title:t.title,artist:t.artist,artwork:a?[{src:a,sizes:"500x500"}]:[]});}catch(e){}
  }
}
function playIndex(k){
  if(!Q.length)return;
  if(typeof SC==="undefined"){toast("Не загрузился плеер SoundCloud. Проверь интернет.",true);return;}
  idx=(k+Q.length)%Q.length;const t=Q[idx];showTrack(t);
  if(Q.length-idx<=5&&!busy&&pfLen!==Q.length){pfLen=Q.length;loadWave(true);}
  if(!widget){
    const f=$("#sc");f.src=embed(t.url);widget=SC.Widget(f);
    widget.bind(SC.Widget.Events.READY,()=>{hook();widget.setVolume(P.volume);});
  }else{
    widget.load(t.url,{auto_play:true,visual:false,show_comments:false,hide_related:true,callback:()=>{hook();widget.setVolume(P.volume);}});
  }
}
async function next(){
  if(!Q.length)return;
  if(idx>=Q.length-1){const f=await loadWave(true);playIndex(f>=0?f:0);}else playIndex(idx+1);
}
function prev(){if(pos>4000&&widget){widget.seekTo(0);return;}playIndex(idx-1);}
function toggle(){if(widget)widget.toggle();}
function seekBy(ms){const d=Q[idx]?Q[idx].dur:0;if(widget&&d)widget.seekTo(Math.max(0,Math.min(d-500,pos+ms)));}
function setVol(v,save){
  v=Math.max(0,Math.min(100,Math.round(v)));P.volume=v;const s=$("#vol");s.value=v;s.style.setProperty("--p",v+"%");
  $("#bMute").innerHTML=ic(v===0?"mute":v<50?"vol1":"vol");if(widget)widget.setVolume(v);if(save)savePrefs();
}
function mute(){if(P.volume>0){lastVol=P.volume;setVol(0,true);}else setVol(lastVol||60,true);}
function renderQueue(){
  const ol=$("#list");ol.textContent="";
  Q.forEach((t,k)=>{const li=E("li",k===idx?"cur":"");li.appendChild(E("b","",t.title));li.appendChild(E("small","",t.artist));li.onclick=()=>{playIndex(k);document.body.classList.remove("showq");};ol.appendChild(li);});
  paintLike();
}
async function loadWave(append){
  if(busy)return -1;busy=true;setBusy(true);
  try{
    const ex=Q.map(t=>t.id).join(",");
    const j=await api("/api/wave"+(append&&ex?("?exclude="+ex):""));
    if(!j.tracks.length)throw new Error("Ничего нового не нашлось. Полайкай ещё треков.");
    if(append){const first=Q.length;Q=Q.concat(j.tracks);renderQueue();return first;}
    Q=j.tracks;idx=-1;renderQueue();busy=false;playIndex(0);return 0;
  }catch(e){
    if(e.message==="not_configured"){toast("Сначала подключи аккаунт в настройках ⚙",true);openSettings("a");}
    else toast(e.message,true);
    return -1;
  }finally{busy=false;setBusy(false);}
}

/* ---------- окна ---------- */
function openModal(s){$(s).hidden=false;}
function closeModal(s){$(s).hidden=true;}
function setWindow(w,h){
  if(winOK){const d=window.devicePixelRatio||1;win("place",{w:Math.round(w*d),h:Math.round(h*d),center:1});return;}
  try{window.resizeTo(w,h);window.moveTo(Math.max(0,(screen.availWidth-w)/2),Math.max(0,(screen.availHeight-h)/2));}catch(e){}
}
function fullscreen(){if(document.fullscreenElement)document.exitFullscreen();else document.documentElement.requestFullscreen().catch(()=>{});}
/* ---------- визуальные эффекты (имитация ритма) ---------- */
const cv=$("#viz"),cx=cv.getContext("2d"),N=64,bars=new Array(N).fill(0);
const parts=Array.from({length:70},()=>({x:Math.random(),y:Math.random(),r:Math.random()*3+1,s:Math.random()*.25+.05}));
function resize(){const d=window.devicePixelRatio||1;cv.width=innerWidth*d;cv.height=innerHeight*d;cx.setTransform(d,0,0,d,0,0);}
addEventListener("resize",resize);resize();
function grad(x0,y0,x1,y1){const g=cx.createLinearGradient(x0,y0,x1,y1);g.addColorStop(0,C1);g.addColorStop(1,C2);return g;}
function frame(){
  const W=innerWidth,H=innerHeight,t=performance.now()/1000;
  cx.clearRect(0,0,W,H);
  const bpm=90+((Q[idx]?Q[idx].id:0)%70);
  const beat=playing?Math.pow(Math.max(0,Math.cos(2*Math.PI*t*bpm/60)),6):0;
  let avg=0;
  for(let i=0;i<N;i++){
    const env=1-(i/N)*.65;
    const target=playing?env*(.2+.8*Math.pow(Math.random(),1.5))*(.5+.5*beat):env*(.07+.05*Math.sin(t*1.4+i*.4));
    bars[i]+=(target-bars[i])*.25;avg+=bars[i];
  }
  avg/=N;
  const cover=$("#cover");
  if(cover&&!$("#player").hidden)cover.style.transform="scale("+(1+avg*.07)+")";
  const m=P.viz;
  if(m==="bars"){
    const w=W/N;cx.fillStyle=grad(0,H,0,H*.45);cx.globalAlpha=.55;
    for(let i=0;i<N;i++){const h=bars[i]*H*.45;cx.beginPath();cx.roundRect(i*w+w*.15,H-h,w*.7,h,w*.3);cx.fill();}
    cx.globalAlpha=1;
  }else if(m==="ring"&&!$("#player").hidden){
    const r=cover.getBoundingClientRect(),cxp=r.left+r.width/2,cyp=r.top+r.height/2,R=Math.min(r.width,r.height)*.54;
    cx.lineCap="round";cx.lineWidth=Math.max(2,R*.035);cx.shadowBlur=14;
    for(let i=0;i<N*2;i++){
      const a=i/(N*2)*Math.PI*2,v=bars[i%N],L=R*.06+v*R*.38;
      cx.strokeStyle=i%2?C1:C2;cx.shadowColor=cx.strokeStyle;
      cx.beginPath();cx.moveTo(cxp+Math.cos(a)*R,cyp+Math.sin(a)*R);cx.lineTo(cxp+Math.cos(a)*(R+L),cyp+Math.sin(a)*(R+L));cx.stroke();
    }
    cx.shadowBlur=0;
  }else if(m==="wave"){
    for(let k=0;k<3;k++){
      cx.beginPath();cx.moveTo(0,H);
      for(let x=0;x<=W;x+=8){
        const y=H*(.78-k*.05)+Math.sin(x*.006*(k+1)+t*(.8+k*.5))*H*(.02+avg*.14)+Math.sin(x*.015+t*1.7)*H*.01*beat;
        cx.lineTo(x,y);
      }
      cx.lineTo(W,H);cx.closePath();cx.globalAlpha=.22;cx.fillStyle=k%2?C1:C2;cx.fill();
    }
    cx.globalAlpha=1;
  }else if(m==="particles"){
    parts.forEach(p=>{
      p.y-=p.s*.003*(1+avg*6);if(p.y<-.05){p.y=1.05;p.x=Math.random();}
      const r=p.r*(1+beat*1.6+avg*2);
      cx.beginPath();cx.arc(p.x*W,p.y*H,r,0,7);cx.globalAlpha=.25+.5*avg+.2*beat;
      cx.fillStyle=p.r>2.5?C1:C2;cx.shadowColor=cx.fillStyle;cx.shadowBlur=12;cx.fill();
    });
    cx.globalAlpha=1;cx.shadowBlur=0;
  }
  requestAnimationFrame(frame);
}
requestAnimationFrame(frame);

/* ---------- жидкое стекло: линза по краям панелей ---------- */
const NS="http://www.w3.org/2000/svg",LDEFS=$("#lgDefs");
const LSEL=["#meta","#queue","#mSet .card","#hd .tools","#heroNote"],GSEL=".cb,.ghost,#meta,#queue,.card,.tools,#heroNote,#toast";
const lensState=new Map();let lensN=0,lensRaf=0;
function mk(n,a){const e=document.createElementNS(NS,n);for(const k in a)e.setAttribute(k,a[k]);return e;}
function lensMap(w,h,r,bz){
  const k=Math.min(.5,600/Math.max(w,h)),mw=Math.max(4,Math.round(w*k)),mh=Math.max(4,Math.round(h*k));
  const c=document.createElement("canvas");c.width=mw;c.height=mh;
  const x=c.getContext("2d"),im=x.createImageData(mw,mh),d=im.data;
  const rr=Math.min(r*k,mw/2,mh/2),b=Math.max(2,Math.min(bz*k,Math.min(mw,mh)/2)),hx=mw/2,hy=mh/2;
  for(let j=0;j<mh;j++){
    for(let i=0;i<mw;i++){
      const px=i+.5-hx,py=j+.5-hy,qx=Math.abs(px)-(hx-rr),qy=Math.abs(py)-(hy-rr);
      const ox=Math.max(qx,0),oy=Math.max(qy,0),out=Math.hypot(ox,oy);
      const depth=-(out+Math.min(Math.max(qx,qy),0)-rr);
      let vx=0,vy=0;
      if(depth<b){
        const t=Math.max(0,depth)/b,m=Math.pow(1-t,2.4);
        let nx,ny;
        if(out>0){nx=ox/out*(px<0?-1:1);ny=oy/out*(py<0?-1:1);}
        else if(qx>qy){nx=px<0?-1:1;ny=0;}else{nx=0;ny=py<0?-1:1;}
        vx=-nx*m;vy=-ny*m;
      }
      const o=(j*mw+i)*4;d[o]=Math.round(128+127*vx);d[o+1]=Math.round(128+127*vy);d[o+2]=128;d[o+3]=255;
    }
  }
  x.putImageData(im,0,0);return c.toDataURL("image/png");
}
function lensBuild(st,w,h,r){
  const key=[w,h,Math.round(r),P.bezel].join();
  if(st.key!==key){st.key=key;st.url=lensMap(w,h,r,P.bezel);}
  const S=P.refrStr,dd=P.disp/100*.3,f=st.f;
  while(f.firstChild)f.removeChild(f.firstChild);
  const img=mk("feImage",{x:0,y:0,width:w,height:h,preserveAspectRatio:"none",result:"m"});
  img.setAttribute("href",st.url);img.setAttributeNS("http://www.w3.org/1999/xlink","xlink:href",st.url);
  f.appendChild(img);
  const dm=(sc,res)=>mk("feDisplacementMap",{in:"SourceGraphic",in2:"m",scale:sc,xChannelSelector:"R",yChannelSelector:"G",result:res});
  if(P.disp<=0){f.appendChild(dm(S,"o"));return;}
  const ch=(sc,res,m)=>{f.appendChild(dm(sc,res+"d"));f.appendChild(mk("feColorMatrix",{in:res+"d",type:"matrix",values:m,result:res}));};
  ch(S*(1+dd),"r","1 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 0 1 0");
  ch(S,"g","0 0 0 0 0 0 1 0 0 0 0 0 0 0 0 0 0 0 1 0");
  ch(S*(1-dd),"b","0 0 0 0 0 0 0 0 0 0 0 0 1 0 0 0 0 0 1 0");
  f.appendChild(mk("feBlend",{in:"r",in2:"g",mode:"screen",result:"rg"}));
  f.appendChild(mk("feBlend",{in:"rg",in2:"b",mode:"screen"}));
}
function lensApply(el){
  if(!P.refract||P.refrStr<=0){el.style.removeProperty("--lf");return;}
  const w=el.offsetWidth,h=el.offsetHeight;if(w<8||h<8)return;
  const r=Math.min(parseFloat(getComputedStyle(el).borderTopLeftRadius)||0,w/2,h/2);
  let st=lensState.get(el);
  if(!st){const id="lg"+(++lensN);st={id:id,f:mk("filter",{id:id,x:0,y:0,width:"100%",height:"100%","color-interpolation-filters":"sRGB"})};LDEFS.appendChild(st.f);lensState.set(el,st);}
  const sig=[w,h,Math.round(r),P.bezel,P.refrStr,P.disp].join();
  if(st.sig!==sig){lensBuild(st,w,h,r);st.sig=sig;}
  el.style.setProperty("--lf","url(#"+st.id+")");
}
function lensAll(){
  cancelAnimationFrame(lensRaf);
  lensRaf=requestAnimationFrame(()=>LSEL.forEach(q=>{const el=document.querySelector(q);if(el)lensApply(el);}));
}
if("ResizeObserver" in window){const ro=new ResizeObserver(lensAll);LSEL.forEach(q=>{const el=document.querySelector(q);if(el)ro.observe(el);});}
document.addEventListener("pointermove",e=>{
  const g=e.target.closest&&e.target.closest(GSEL);if(!g)return;
  const b=g.getBoundingClientRect();g.style.setProperty("--mx",(e.clientX-b.left)+"px");g.style.setProperty("--my",(e.clientY-b.top)+"px");
},{passive:true});

/* ---------- подключение кнопок ---------- */
buildCtl();
function initIcons(){
  const m={bPrev:"prev",bBack:"back",bFwd:"fwd",bNext:"next",bMini:"mini",bQ:"list",bFull:"full",bSet:"gear",wMin:"min",wMax:"max",wClose:"close",bClose:"close"};
  for(const k in m)$("#"+k).innerHTML=ic(m[k]);
  $("#bPlay").innerHTML=ic("play");$("#bMute").innerHTML=ic("vol");$("#bLike").innerHTML=ic("heart");$(".o-play").innerHTML=ic("play");
}
initIcons();
$("#orb").onclick=()=>loadWave(false);
$("#bWave").onclick=()=>loadWave(false);
$("#bPlay").onclick=toggle;$("#bNext").onclick=next;$("#bPrev").onclick=prev;
$("#bBack").onclick=()=>seekBy(-10000);$("#bFwd").onclick=()=>seekBy(10000);$("#bMute").onclick=mute;$("#bLike").onclick=like;
$("#vol").addEventListener("input",e=>setVol(+e.target.value,true));
const seek=$("#seek");
seek.addEventListener("input",()=>{seeking=true;const d=Q[idx]?Q[idx].dur:0;$("#tCur").textContent=fmt(seek.value/1000*d);seek.style.setProperty("--p",(seek.value/10)+"%");});
seek.addEventListener("change",()=>{const d=Q[idx]?Q[idx].dur:0;if(widget&&d)widget.seekTo(seek.value/1000*d);setTimeout(()=>{seeking=false;},400);});
$("#wMin").onclick=()=>win("min");$("#wMax").onclick=()=>win("max");
$("#wClose").onclick=()=>{win("close").then(()=>setTimeout(()=>window.close(),300));};
{const hd=document.querySelector("header");let busyD=false,nextD=null;
 const pump=()=>{if(busyD||!nextD)return;busyD=true;const v=nextD;nextD=null;win("dragmove",v).finally(()=>{busyD=false;pump();});};
 hd.addEventListener("pointerdown",e=>{
  if(e.button!==0||!winOK||e.target.closest("button")||document.fullscreenElement)return;
  dg={x:e.screenX,y:e.screenY};hd.setPointerCapture(e.pointerId);busyD=true;
  win("dragstart",{}).finally(()=>{busyD=false;pump();});
 });
 hd.addEventListener("pointermove",e=>{if(!dg)return;const d=window.devicePixelRatio||1;nextD={dx:Math.round((e.screenX-dg.x)*d),dy:Math.round((e.screenY-dg.y)*d)};pump();});
 hd.addEventListener("pointerup",()=>{dg=null;nextD=null;});
 hd.addEventListener("dblclick",e=>{if(!e.target.closest("button")&&winOK)win("max");});}
{let rs=null,busyR=false,nextR=null;
 const pumpR=()=>{if(busyR||!nextR)return;busyR=true;const v=nextR;nextR=null;win("rmove",v).finally(()=>{busyR=false;pumpR();});};
 document.querySelectorAll("#grips i").forEach(g=>{
  g.addEventListener("pointerdown",e=>{
   if(e.button!==0||!winOK)return;e.preventDefault();
   rs={e:g.dataset.e,x:e.screenX,y:e.screenY};g.setPointerCapture(e.pointerId);busyR=true;
   win("rstart",{}).finally(()=>{busyR=false;pumpR();});
  });
  g.addEventListener("pointermove",e=>{if(!rs)return;const d=window.devicePixelRatio||1;nextR={edge:rs.e,dx:Math.round((e.screenX-rs.x)*d),dy:Math.round((e.screenY-rs.y)*d)};pumpR();});
  const end=()=>{rs=null;nextR=null;};
  g.addEventListener("pointerup",end);g.addEventListener("pointercancel",end);
 });}
addEventListener("resize",applyWin);
addEventListener("pagehide",()=>{flushPrefs(true);try{fetch("/api/bye",{method:"POST",keepalive:true,headers:{"X-Key":KEY,"Content-Type":"application/json"},body:"{}"});}catch(e){}});
document.addEventListener("visibilitychange",()=>{if(document.visibilityState==="hidden")flushPrefs(true);});
$("#bQ").onclick=()=>document.body.classList.toggle("showq");
$("#bMini").onclick=()=>setP("mini",P.mini?0:1);
$("#bFull").onclick=fullscreen;
$("#bSet").onclick=()=>openSettings();$("#bClose").onclick=()=>closeModal("#mSet");
const grid=$("#tgrid");
THEMES.forEach(([id,name,c0,c1,c2])=>{
  const b=E("button","th");b.dataset.themeBtn=id;
  const sw=E("i");sw.style.background="linear-gradient(135deg,"+c0+","+c1+" 55%,"+c2+")";
  b.appendChild(sw);b.appendChild(E("span","",name));
  b.onclick=()=>{P.theme=id;applyPrefs();savePrefs();};grid.appendChild(b);
});
{const st=$("#stars");for(let k=0;k<90;k++){const i=E("i"),z=Math.random()*2.2+.8;
  i.style.cssText="left:"+Math.random()*100+"%;top:"+Math.random()*100+"%;width:"+z+"px;height:"+z+"px;opacity:"+(.35+Math.random()*.6)+";animation-delay:-"+Math.random()*4+"s;animation-duration:"+(2.5+Math.random()*3)+"s";st.appendChild(i);}}
document.querySelectorAll("#tabs button").forEach(b=>b.onclick=()=>openSettings(b.dataset.tab));
document.querySelectorAll(".chip[data-viz]").forEach(b=>b.onclick=()=>{P.viz=b.dataset.viz;applyPrefs();savePrefs();});
document.querySelectorAll(".chip[data-bg]").forEach(b=>b.onclick=()=>{
  if(b.dataset.bg==="custom"&&!customBg){$("#fileBg").click();return;}
  P.bg=b.dataset.bg;applyPrefs();savePrefs();
});
$("#bPick").onclick=()=>$("#fileBg").click();
$("#bBgDel").onclick=async()=>{
  try{await api("/api/bg",{data:""});}catch(e){}
  customBg="";if(P.bg==="custom")P.bg="cover";applyPrefs();savePrefs();toast("Своя картинка убрана");
};
$("#fileBg").onchange=e=>{
  const f=e.target.files[0];if(!f)return;
  const img=new Image(),url=URL.createObjectURL(f);
  img.onload=async()=>{
    const k=Math.min(1,1920/Math.max(img.width,img.height)),c=document.createElement("canvas");
    c.width=Math.round(img.width*k);c.height=Math.round(img.height*k);
    c.getContext("2d").drawImage(img,0,0,c.width,c.height);URL.revokeObjectURL(url);
    const data=c.toDataURL("image/jpeg",.84);
    try{await api("/api/bg",{data:data});customBg=data;P.bg="custom";applyPrefs();savePrefs();toast("Фон установлен");}
    catch(err){toast(err.message,true);}
  };
  img.onerror=()=>toast("Не удалось открыть картинку",true);
  img.src=url;e.target.value="";
};
document.querySelectorAll("[data-w]").forEach(b=>b.onclick=()=>{
  const w=+b.dataset.w,h=+b.dataset.h,m=w<500?1:0;
  if(m&&!P.mini&&outerWidth>500){P.nw=outerWidth;P.nh=outerHeight;}
  P.mini=m;APPLIED.mini=m;document.body.classList.toggle("mini",!!m);
  setWindow(w,h);applyPrefs();savePrefs();
});
$("#bCenter").onclick=()=>{if(winOK)win("place",{center:1});else setWindow(outerWidth,outerHeight);};
PRE.forEach(([id,name,v])=>{const b=E("button","chip",name);b.dataset.pre=id;b.onclick=()=>{Object.assign(P,v);applyPrefs();savePrefs();};$("#presets").appendChild(b);});
$("#bResetTab").onclick=()=>{
  const tab=document.querySelector("#tabs button.on").dataset.tab;
  (RESET[tab]||[]).forEach(k=>{P[k]=DEF[k];});applyPrefs();savePrefs();toast("Раздел сброшен");
};
{let armed=0;const b=$("#bResetAll");
 b.onclick=()=>{
  if(!armed){armed=1;b.textContent="Точно сбросить всё?";setTimeout(()=>{armed=0;b.textContent="Сбросить всё";},3000);return;}
  armed=0;b.textContent="Сбросить всё";
  const keep={volume:P.volume,tab:P.tab};Object.assign(P,DEF,keep);applyPrefs();savePrefs();toast("Все настройки сброшены");
 };}
addEventListener("resize",moveInd);
function showLnks(l,err){$("#lnkMsg").textContent=(l&&l.length)?("Ярлыки: "+l.join("  ·  ")):("Ярлыка пока нет"+(err?" ("+err+")":""));}
function paintAccount(name){
  configured=true;$("#inTok").value="";$("#inTok").placeholder="токен сохранён, вводить заново не нужно";
  $("#cfgMsg").textContent="Подключено"+(name?": "+name:"");
  $("#heroNote").textContent="";$("#heroGreet").textContent=greet(name);paintHero();
}
$("#bSave").onclick=async()=>{
  const m=$("#cfgMsg");m.textContent="Проверяю…";
  try{
    const j=await api("/api/config",{client_id:$("#inCid").value.trim(),token:$("#inTok").value.trim()});
    paintAccount(j.name);toast("Аккаунт подключён и сохранён");
  }catch(e){m.textContent="Ошибка: "+e.message;}
};
$("#bLogout").onclick=async()=>{
  try{await api("/api/logout",{});}catch(e){}
  configured=false;$("#inCid").value="";$("#inTok").value="";$("#inTok").placeholder="вставь токен";
  $("#cfgMsg").textContent="Вы вышли из аккаунта";$("#heroGreet").textContent="";$("#heroNote").textContent="Сначала подключи аккаунт: нажми ⚙ и вставь client_id и токен.";
};
$("#bShort").onclick=async()=>{
  try{
    const j=await api("/api/shortcut",{});
    try{const t=await api("/api/status");showLnks(t.lnks,t.short_err);}catch(e){}
    if(j.ok)toast("Ярлык «Моя волна» создан");
    else toast(j.res==="na"?"Ярлыки создаются только в Windows":"Не получилось создать ярлык: "+(j.err||"неизвестная ошибка"),true);
  }catch(e){toast(e.message,true);}
};
document.querySelectorAll(".modal").forEach(m=>m.addEventListener("click",e=>{if(e.target===m)m.hidden=true;}));
addEventListener("keydown",e=>{
  if(/INPUT|SELECT|TEXTAREA/.test(e.target.tagName)&&e.target.type!=="range")return;
  if(e.key==="Escape"){document.querySelectorAll(".modal").forEach(m=>m.hidden=true);document.body.classList.remove("showq");return;}
  if(!Q.length)return;
  const k=e.key.toLowerCase();
  if(e.code==="Space"){e.preventDefault();toggle();}
  else if(e.key==="ArrowRight"){e.preventDefault();seekBy(10000);}
  else if(e.key==="ArrowLeft"){e.preventDefault();seekBy(-10000);}
  else if(e.key==="ArrowUp"){e.preventDefault();setVol(P.volume+5,true);}
  else if(e.key==="ArrowDown"){e.preventDefault();setVol(P.volume-5,true);}
  else if(k==="n")next();else if(k==="p")prev();else if(k==="m")mute();else if(k==="l")like();else if(k==="f")fullscreen();
});
if("mediaSession" in navigator){
  const ms=navigator.mediaSession;
  [["play",toggle],["pause",toggle],["previoustrack",prev],["nexttrack",next]].forEach(([a,f])=>{try{ms.setActionHandler(a,f);}catch(e){}});
  try{ms.setActionHandler("seekto",d=>{if(widget&&d.seekTime!=null)widget.seekTo(d.seekTime*1000);});}catch(e){}
}
const ping=()=>api("/api/ping?t="+encodeURIComponent(document.title)).catch(()=>{});
setInterval(ping,5000);
(async()=>{
  let s={};
  let sp={};
  try{s=await api("/api/status");sp=s.prefs||{};Object.assign(P,sp);delete P.geo;configured=s.configured;liked=new Set(s.likes||[]);}catch(e){}
  if(P.bg==="custom"){try{customBg=(await api("/api/bg")).data||"";}catch(e){}if(!customBg)P.bg="cover";}
  winOK=!!s.win;
  {const had=Object.keys(sp).some(k=>k!=="geo");
   if(had&&(+sp.v||0)<3){
     if(!sp.v)Object.assign(P,{opacity:88,panel:45,hideBar:1});
     Object.assign(P,PRE[0][2],{cropAdj:0,panel:sp.panel!=null?sp.panel:PRE[0][2].panel});P.v=3;savePrefs();
   }else P.v=3;}
  applyPrefs();setVol(P.volume,false);
  ping();
  if(s.client_id)$("#inCid").value=s.client_id;paintHero();
  showLnks(s.lnks,s.short_err);
  if(configured)paintAccount(s.name);
  else{$("#heroNote").textContent="Сначала подключи аккаунт: нажми ⚙ и вставь client_id и токен.";openSettings("a");}
  const sh=t=>{
    showLnks(t.lnks,t.short_err);
    if(t.shortcut==="created")toast("Ярлык «Моя волна» создан: рабочий стол, меню Пуск и папка с файлом");
    else if(t.shortcut==="fail")toast("Ярлык не создался: "+(t.short_err||"неизвестная ошибка"),true);
  };
  sh(s);
  if(s.shortcut===""){setTimeout(async()=>{try{sh(await api("/api/status"));}catch(e){}},5000);}
})();
</script>
</body></html>
"""

if __name__ == "__main__":
    main()