import hashlib
import hmac
import json
import os
import re
import threading
import time
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timedelta
from typing import Any
from urllib.parse import parse_qsl, parse_qs, quote, unquote, urlencode, urljoin, urlparse, urlsplit, urlunsplit
from zoneinfo import ZoneInfo

import requests
import urllib3
from bs4 import BeautifulSoup
from flask import Flask, abort, jsonify, redirect, request

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

TR_TZ = ZoneInfo("Europe/Istanbul")

app = Flask(__name__)

# İstemciye ham (encode'suz) url= biçimi üretmek istersen True yap; standart HLS/oynatıcı için False bırak.
RAW_SEGMENT_WRAP = os.environ.get("RAW_SEGMENT_WRAP", "0").strip().lower() in {"1", "true", "yes"}

MEDIA_EXT_RE = re.compile(
    r"\.(?:ts|mp4|mkv|m4v|m4i|m4s|webm|avi|mov|flv|m2ts|mts|mp3|aac|m4a|ogg|wav)(?:$|[?#&])",
    re.IGNORECASE,
)

M3U8_RE = re.compile(r"https?://[^\s\"'<>\\]+\.m3u8[^\s\"'<>\\]*", re.IGNORECASE)
SRC_M3U8_RE = re.compile(
    r"""(?:src|data-src)\s*[:=]\s*["']?(https?://[^"'\s<>\\]+\.m3u8[^"'\s<>\\]*)""",
    re.IGNORECASE,
)

HEADERS = {
    "User-Agent": (
        "Mozilla/5.0 (Windows NT 10.0; Win64; x64) "
        "AppleWebKit/537.36 (KHTML, like Gecko) "
        "Chrome/124.0.0.0 Safari/537.36"
    ),
    "Accept": "*/*",
}

RECTV_CFG = {
    "id": "rectv",
    "name": "RecTV",
    "bases": [
        "https://a.psrectv80.xyz",
        "https://m.prectv72.lol",
        "https://rectvapkindir34.xyz",
    ],
    "ua": "app okhttp/4.12.0",
    "client_id": "rectv-android",
    "app_version": "22.0.6",
    "hmac_key": "3508611138826751fdf77beaa6f93eb93fd27e6a5acb910e7aad22665513dd6e",
    "k1": "4F5A9C3D9A86FA54EACEDDD635185",
    "k2": "c3c5bd17-e37b-4b94-a944-8a3688a30452",
    "f5": "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855",
    "max_pages": 15,
    "output_dir": "rec",
    "refresh_hour": 3,
    "refresh_minute": 0,
    "url_cache_ttl_sec": 1800,
    "probe_channel": "SÖZCÜ_TV",
    "retry_empty_sec": 45.0,
    "retry_err_sec": 300.0,
}

BEIN_SLOTS: list[tuple[str, list[str]]] = [
    ("bs1", ["bein sports 1", "beın sports 1", "bein sport 1", "beın sport 1", "bs1"]),
    ("bs2", ["bein sports 2", "beın sports 2", "bein sport 2", "beın sport 2", "bs2"]),
    ("bs3", ["bein sports 3", "beın sports 3", "bein sport 3", "beın sport 3", "bs3"]),
    ("bs4", ["bein sports 4", "beın sports 4", "bein sport 4", "beın sport 4", "bs4"]),
    ("bs5", ["bein sports 5", "beın sports 5", "bein sport 5", "beın sport 5", "bs5"]),
    ("bsmax1", ["bein sports max 1", "beın sports max 1", "bein max 1", "beın max 1", "bsmax1", "bs max 1"]),
    ("bsmax2", ["bein sports max 2", "beın sports max 2", "bein max 2", "beın max 2", "bsmax2", "bs max 2"]),
]

_LOCK = threading.Lock()
_START_LOCK = threading.Lock()
_WAKE_EVENT = threading.Event()
_STARTED = False
_URL_CACHE: dict[str, tuple[Any, ...]] = {}
_STREAM_MAP: dict[str, list[str]] = {}
_NEXT_REFRESH_AT: datetime | None = None
_RECTV_EXPIRES_TS: float = 0.0
_LAST_SYNC_BASE: str | None = None
_LAST_EXPORTED: int = 0


def _public_origin() -> str:
    host = (request.headers.get("X-Forwarded-Host") or request.host or "").split(",")[0].strip()
    proto = (request.headers.get("X-Forwarded-Proto") or request.scheme or "http").split(",")[0].strip()
    if not host:
        host = "localhost:5000"
    return f"{proto}://{host}"


def _clean_ercdn_query(url: str) -> str:
    fixed = re.sub(r"([?&][^?]+)\?", r"\1&", url).rstrip("?&")
    parts = urlsplit(fixed)
    if not parts.query:
        return fixed

    last_values: dict[str, str] = {}
    order: list[str] = []
    for k, v in parse_qsl(parts.query, keep_blank_values=True):
        if k not in last_values:
            order.append(k)
        last_values[k] = v

    clean_qs = urlencode([(k, last_values[k]) for k in order], safe=":/")
    return urlunsplit((parts.scheme, parts.netloc, parts.path, clean_qs, parts.fragment))


def _wrap_segment_url(segment_url: str, raw_wrap: bool | None = None) -> str:
    cleaned = _clean_ercdn_query(segment_url)
    if "/noproxy-getcontent.m3u8?url=" in cleaned or "/noproxy-getcontent-m3u8" in cleaned:
        return cleaned
    use_raw = RAW_SEGMENT_WRAP if raw_wrap is None else raw_wrap
    if use_raw:
        return f"{_public_origin()}/noproxy-getcontent.m3u8?url={cleaned}"
    return f"{_public_origin()}/noproxy-getcontent.m3u8?url={quote(cleaned, safe='')}"


def _wrap_noproxy_getcontent(target_url: str) -> str:
    return _wrap_segment_url(target_url, raw_wrap=False)


def _extract_full_url_param() -> str:
    qs_bytes = request.query_string or b""
    qs = qs_bytes.decode("latin-1", errors="replace")
    m = re.search(r"(?:^|&)url=(.+)$", qs)
    if m:
        val = m.group(1)
        if "%" in val:
            val = unquote(val)
        return val.strip()
    return (request.args.get("url") or "").strip()


def _is_html_response(response_headers, sample_bytes: bytes) -> bool:
    ctype = (response_headers.get("Content-Type") or "").lower() if response_headers else ""
    if "text/html" in ctype or "application/xhtml+xml" in ctype:
        return True
    head = (sample_bytes or b"").lstrip().lower()
    return head.startswith((b"<!doctype html", b"<html", b"<head", b"<body"))


def _is_octet_stream(response_headers) -> bool:
    if not response_headers:
        return False
    ctype = (response_headers.get("Content-Type") or "").lower()
    return "application/octet-stream" in ctype


def _is_media_format(url: str, response_headers=None, allow_octet_stream: bool = True) -> bool:
    if url:
        parsed = urlparse(url)
        path = (parsed.path or "").lower()
        if MEDIA_EXT_RE.search(url) or MEDIA_EXT_RE.search(path):
            return True
    if response_headers:
        ctype = (response_headers.get("Content-Type") or "").lower()
        if ctype.startswith(("video/", "audio/")):
            return True
        if allow_octet_stream and "application/octet-stream" in ctype:
            return True
    return False


def now_tr() -> datetime:
    return datetime.now(TR_TZ)


def next_0300_tr(now: datetime | None = None) -> datetime:
    current = (now or now_tr()).astimezone(TR_TZ)
    target = current.replace(
        hour=RECTV_CFG["refresh_hour"],
        minute=RECTV_CFG["refresh_minute"],
        second=0,
        microsecond=0,
    )
    if current >= target:
        target += timedelta(days=1)
    return target


def next_0300_ts(now: datetime | None = None) -> float:
    return next_0300_tr(now).timestamp()


def norm_tr(text: str) -> str:
    t = text.lower().replace("ı", "i").replace("İ", "i")
    return re.sub(r"\s+", " ", t).strip()


def clean_url(raw: str) -> str:
    return raw.strip().rstrip("\\,;)\"'")


def sanitize_filename(name: str) -> str:
    cleaned = re.sub(r'[\\/*?:"<>|]+', "_", name).strip()
    cleaned = re.sub(r"\s+", "_", cleaned)
    return cleaned or "kanal"


def has_rectv_scheme(url: str) -> bool:
    return url.strip().lower().startswith(("rectv://", "rectv:"))


def get_output_dir() -> str:
    base_dir = os.path.dirname(os.path.abspath(__file__))
    out_dir = os.path.join(base_dir, RECTV_CFG["output_dir"])
    os.makedirs(out_dir, exist_ok=True)
    return out_dir


def normalize_tokens(channel_hint: str) -> list[str]:
    cleaned = re.sub(r"-\d+$", "", norm_tr(channel_hint))
    parts = [p for p in re.split(r"[^a-z0-9]+", cleaned) if p]
    tokens = set(parts)
    joined = "".join(parts)
    if joined:
        tokens.add(joined)
    if cleaned:
        tokens.add(cleaned)
    return sorted(tokens, key=len, reverse=True)


def score_m3u8(url: str, tokens: list[str], page_channel: str, bonus: int = 0) -> int:
    u = url.lower()
    score = bonus
    for t in tokens:
        if len(t) >= 3 and t in u:
            score += 20 + len(t)
    if page_channel and page_channel.lower() in u:
        score += 30
    if "kanal34" in u and "kanal34" not in tokens:
        score -= 100
    return score


def fetch_html(url: str, referer: str | None = None) -> str:
    parsed = urlparse(url)
    origin = f"{parsed.scheme}://{parsed.netloc}"
    hdrs = {
        **HEADERS,
        "Referer": referer or (origin + "/"),
        "Origin": origin,
    }
    resp = requests.get(url, headers=hdrs, timeout=15, verify=False)
    resp.raise_for_status()
    return resp.text.replace(r"\/", "/")


def extract_src_m3u8(html: str, base_url: str) -> list[str]:
    found: list[str] = []
    soup = BeautifulSoup(html, "html.parser")
    for tag in soup.find_all(attrs={"src": True}):
        val = clean_url(urljoin(base_url, str(tag.get("src"))))
        if ".m3u8" in val.lower() and val.startswith(("http://", "https://")):
            found.append(val)
    for m in SRC_M3U8_RE.findall(html):
        val = clean_url(m)
        if val not in found:
            found.append(val)
    return list(dict.fromkeys(found))


def extract_expires_ts(url: str) -> float | None:
    if not url:
        return None
    try:
        decoded = unquote(url.strip())
        parsed = urlparse(decoded)
        qs = parse_qs(parsed.query)
        for key in ("expires", "exp", "expire", "e"):
            vals = qs.get(key)
            if not vals:
                continue
            raw = str(vals[0]).strip()
            if raw.isdigit():
                val = int(raw)
                ts = float(val // 1000 if val > 10**11 else val)
                if ts > 1_000_000_000:
                    return ts
        m = re.search(r"[?&](?:expires|exp|expire|e)=(\d{10,13})", decoded, re.IGNORECASE)
        if m:
            val = int(m.group(1))
            ts = float(val // 1000 if val > 10**11 else val)
            if ts > 1_000_000_000:
                return ts
    except Exception:
        pass
    return None


def set_url_cache(cache_key: str, m3u8_url: str, expires_at: float) -> float:
    with _LOCK:
        _URL_CACHE[cache_key] = (expires_at, m3u8_url)
    return expires_at


def _hmac_sha256_hex(key_str: str, msg: str) -> str:
    return hmac.new(key_str.encode("utf-8"), msg.encode("utf-8"), hashlib.sha256).hexdigest()


def _rectv_http_get(url: str, headers: dict[str, str] | None = None, timeout: int = 12) -> tuple[int, str]:
    req_headers = headers or {"user-agent": RECTV_CFG["ua"]}
    try:
        r = requests.get(url, headers=req_headers, timeout=timeout, verify=True)
        return r.status_code, r.text
    except requests.exceptions.SSLError:
        r = requests.get(url, headers=req_headers, timeout=timeout, verify=False)
        return r.status_code, r.text


def _rectv_nonce(base: str) -> str | None:
    try:
        st, txt = _rectv_http_get(f"{base}/api/attest/nonce")
        if st == 200:
            return json.loads(txt).get("nonce") or None
    except Exception:
        pass
    return None


def _rectv_signed_get(base: str, path: str) -> tuple[int, str]:
    def attempt(nonce: str) -> tuple[int, str]:
        ts = str(int(time.time()))
        msg = f"GET\n{path}\n{ts}\n{nonce}\n{RECTV_CFG['f5']}"
        sig = _hmac_sha256_hex(RECTV_CFG["hmac_key"], msg)
        hdrs = {
            "user-agent": RECTV_CFG["ua"],
            "X-Signature": sig,
            "X-Timestamp": ts,
            "X-Nonce": nonce,
            "X-Client-Id": RECTV_CFG["client_id"],
            "X-App-Version": RECTV_CFG["app_version"],
        }
        return _rectv_http_get(f"{base}{path}", headers=hdrs)

    nonce = _rectv_nonce(base)
    if not nonce:
        return 0, "[]"
    st, txt = attempt(nonce)
    if "nonce_replay" in txt:
        nonce2 = _rectv_nonce(base)
        if nonce2:
            return attempt(nonce2)
    return st, txt


def _rectv_signed_json(base: str, path: str) -> Any:
    try:
        st, txt = _rectv_signed_get(base, path)
        if st == 200:
            return json.loads(txt)
    except Exception:
        pass
    return None


def _pick_rectv_base() -> str | None:
    probe_path = f"/api/channel/by/filtres/0/0/0/{RECTV_CFG['k1']}/{RECTV_CFG['k2']}/"
    for base in RECTV_CFG["bases"]:
        data = _rectv_signed_json(base, probe_path)
        if isinstance(data, list) and data:
            return base
    return None


def _get_valid_urls(item: dict[str, Any]) -> list[str]:
    out: list[str] = []
    srcs = item.get("sources") or []
    if not isinstance(srcs, list):
        return out
    for src in srcs:
        if isinstance(src, dict) and src.get("url"):
            u = str(src["url"]).strip()
            if u:
                out.append(u)
    return out


def _find_bein_haber_domain(rows: list[dict[str, Any]]) -> str | None:
    for item in rows:
        title_n = norm_tr(str(item.get("title") or ""))
        urls = _get_valid_urls(item)
        if urls and ("bein haber" in title_n or "bein sports haber" in title_n):
            p = urlparse(urls[0])
            if p.scheme and p.netloc:
                return f"{p.scheme}://{p.netloc}"
    for item in rows:
        for u in _get_valid_urls(item):
            if re.search(r"/hls/bs(max)?[1-5]/index\.m3u8", u, re.IGNORECASE):
                p = urlparse(u)
                if p.scheme and p.netloc:
                    return f"{p.scheme}://{p.netloc}"
    return None


def _match_bein_slot(title: str) -> str | None:
    t = norm_tr(title)
    for slot, patterns in BEIN_SLOTS:
        for pat in patterns:
            if re.search(rf"(?<![a-z0-9]){re.escape(pat)}(?![a-z0-9])", t):
                return slot
    return None


def _fetch_all_rectv_channels(base: str) -> list[dict[str, Any]]:
    all_rows: list[dict[str, Any]] = []
    seen: set[str] = set()
    for page in range(RECTV_CFG["max_pages"]):
        path = f"/api/channel/by/filtres/0/0/{page}/{RECTV_CFG['k1']}/{RECTV_CFG['k2']}/"
        rows = _rectv_signed_json(base, path)
        if not isinstance(rows, list) or not rows:
            break
        added = 0
        for r in rows:
            if not isinstance(r, dict) or not r.get("title"):
                continue
            title = str(r["title"]).strip()
            sig = "|".join(_get_valid_urls(r))
            key = f"{norm_tr(title)}||{sig}"
            if key not in seen:
                seen.add(key)
                all_rows.append(r)
                added += 1
        if added == 0:
            break
    return all_rows


def _load_stream_map_from_disk() -> dict[str, list[str]]:
    out_dir = get_output_dir()
    loaded: dict[str, list[str]] = {}
    for fname in os.listdir(out_dir):
        if not fname.endswith(".m3u8"):
            continue
        safe_name = fname[:-5]
        fpath = os.path.join(out_dir, fname)
        urls: list[str] = []
        try:
            with open(fpath, "r", encoding="utf-8") as f:
                for line in f:
                    s = line.strip()
                    if s and not s.startswith("#"):
                        urls.append(s)
        except Exception:
            continue
        if urls:
            loaded[safe_name] = list(dict.fromkeys(urls))
    return loaded


def _compute_rectv_expires_ts(stream_map: dict[str, list[str]], now_dt: datetime) -> float:
    now_ts = now_dt.timestamp()
    probe_key = sanitize_filename(RECTV_CFG["probe_channel"])
    probe_urls = stream_map.get(probe_key) or []
    timestamps: list[float] = [ts for u in probe_urls if (ts := extract_expires_ts(u)) is not None]

    if not timestamps:
        for urls in stream_map.values():
            for u in urls:
                ts = extract_expires_ts(u)
                if ts is not None:
                    timestamps.append(ts)

    future = [ts for ts in timestamps if ts > now_ts]
    if future:
        return min(future)
    if timestamps:
        return max(timestamps)
    return next_0300_ts(now_dt)


def sync_rectv_channels(force: bool = False) -> tuple[str, int]:
    global _NEXT_REFRESH_AT, _RECTV_EXPIRES_TS, _LAST_SYNC_BASE, _LAST_EXPORTED, _STREAM_MAP
    now = now_tr()
    now_ts = now.timestamp()

    if not force and _STREAM_MAP and _RECTV_EXPIRES_TS and now_ts < _RECTV_EXPIRES_TS:
        return _LAST_SYNC_BASE or "cache", _LAST_EXPORTED

    with _LOCK:
        now = now_tr()
        now_ts = now.timestamp()
        if not force and _STREAM_MAP and _RECTV_EXPIRES_TS and now_ts < _RECTV_EXPIRES_TS:
            return _LAST_SYNC_BASE or "cache", _LAST_EXPORTED

        active_base = _pick_rectv_base()
        if not active_base:
            raise RuntimeError("Hiçbir RecTV base adresinden kanal listesi alınamadı.")

        channels = _fetch_all_rectv_channels(active_base)
        if not channels:
            raise RuntimeError(f"{active_base} üzerinde RecTV kanalı bulunamadı.")

        out_dir = get_output_dir()
        bein_domain = _find_bein_haber_domain(channels)
        new_map: dict[str, list[str]] = {}

        for item in channels:
            title = str(item.get("title") or "").strip()
            if not title:
                continue
            target_urls = _get_valid_urls(item)
            if not target_urls:
                slot = _match_bein_slot(title)
                if slot and bein_domain:
                    gen_url = f"{bein_domain}/hls/{slot}/index.m3u8"
                    try:
                        st, _ = _rectv_http_get(gen_url, timeout=5)
                        if st == 200:
                            target_urls.append(gen_url)
                    except Exception:
                        pass
            if not target_urls:
                continue

            safe_name = sanitize_filename(title)
            merged = list(dict.fromkeys(new_map.get(safe_name, []) + target_urls))
            new_map[safe_name] = merged

        exported = 0
        for safe_name, merged_urls in new_map.items():
            fpath = os.path.join(out_dir, f"{safe_name}.m3u8")
            tmp_path = f"{fpath}.tmp"
            lines = ["#EXTM3U", "#EXT-X-VERSION:3"]
            for u in merged_urls:
                lines.append("#EXT-X-STREAM-INF:BANDWIDTH=8000000")
                lines.append(u)
                exported += 1
            with open(tmp_path, "w", encoding="utf-8") as f:
                f.write("\n".join(lines) + "\n")
            os.replace(tmp_path, fpath)

        exp_ts = _compute_rectv_expires_ts(new_map, now)
        _STREAM_MAP = new_map
        _LAST_SYNC_BASE = active_base
        _LAST_EXPORTED = exported
        _RECTV_EXPIRES_TS = exp_ts
        _NEXT_REFRESH_AT = datetime.fromtimestamp(exp_ts, TR_TZ)

        probe_key = sanitize_filename(RECTV_CFG["probe_channel"])
        if probe_key in new_map:
            _URL_CACHE[f"rectv||rectv://{RECTV_CFG['probe_channel']}||||"] = (exp_ts, new_map[probe_key][0])

        return active_base, exported


def _find_rectv_urls_cached(hint: str) -> list[str] | None:
    if not _STREAM_MAP:
        disk = _load_stream_map_from_disk()
        if disk:
            with _LOCK:
                if not _STREAM_MAP:
                    _STREAM_MAP.update(disk)

    if not _STREAM_MAP:
        return None

    slug = sanitize_filename(re.sub(r"-\d+$", "", hint.strip()))
    if slug in _STREAM_MAP:
        return _STREAM_MAP[slug]

    tokens = normalize_tokens(hint)
    for key, urls in _STREAM_MAP.items():
        key_n = norm_tr(key)
        if any(len(t) >= 3 and t in key_n for t in tokens):
            return urls
    return None


def is_rectv_url(url: str) -> bool:
    if has_rectv_scheme(url):
        return True
    host = urlparse(url).netloc.lower()
    return any(h in host for h in ("rectv", "prectv"))


def _background_rectv_loop() -> None:
    global _RECTV_EXPIRES_TS, _NEXT_REFRESH_AT
    disk_map = _load_stream_map_from_disk()
    if disk_map and not _STREAM_MAP:
        with _LOCK:
            if not _STREAM_MAP:
                _STREAM_MAP.update(disk_map)

    while True:
        now_dt = now_tr()
        now_ts = now_dt.timestamp()
        needs_sync = (
            not _STREAM_MAP
            or not _RECTV_EXPIRES_TS
            or now_ts >= (_RECTV_EXPIRES_TS - 60.0)
        )

        if needs_sync:
            try:
                base, exported = sync_rectv_channels(force=True)
                print(f"[rectv-auto] ok base={base} exported={exported} channels={len(_STREAM_MAP)}")
            except Exception as e:
                print(f"[rectv-auto] err: {e}")
                sleep_sec = RECTV_CFG["retry_empty_sec"] if not _STREAM_MAP else RECTV_CFG["retry_err_sec"]
                _WAKE_EVENT.clear()
                _WAKE_EVENT.wait(timeout=sleep_sec)
                continue

        now_ts = now_tr().timestamp()
        target_ts = _RECTV_EXPIRES_TS or next_0300_ts(now_tr())
        sleep_sec = max(5.0, (target_ts - 60.0) - now_ts)
        _WAKE_EVENT.clear()
        _WAKE_EVENT.wait(timeout=sleep_sec)


def ensure_background_updater() -> None:
    global _STARTED
    with _START_LOCK:
        if _STARTED:
            return
        threading.Thread(target=_background_rectv_loop, daemon=True).start()
        _STARTED = True


@app.route("/rec", methods=["GET", "HEAD"])
def rec_index():
    items = {k: f"/rec/{k}.m3u8" for k in sorted(_STREAM_MAP.keys())}
    return jsonify({
        "count": len(items),
        "now_tr": now_tr().isoformat(),
        "expires_at_tr": datetime.fromtimestamp(_RECTV_EXPIRES_TS, TR_TZ).isoformat() if _RECTV_EXPIRES_TS else None,
        "next_refresh_at_tr": _NEXT_REFRESH_AT.isoformat() if _NEXT_REFRESH_AT else None,
        "channels": items,
    })


@app.route("/rec/<name>.m3u8", methods=["GET", "HEAD"])
def rec_redirect(name: str):
    safe_name = sanitize_filename(name)
    raw_urls = _STREAM_MAP.get(safe_name) or _find_rectv_urls_cached(name)
    if not raw_urls:
        abort(404)

    urls = list(dict.fromkeys(u.strip() for u in raw_urls if u and u.strip()))
    if not urls:
        abort(404)

    target_raw = request.args.get("target", "").strip()
    if target_raw == "1":
        return redirect(urls[0], code=302)
    if target_raw == "2":
        return redirect(urls[1] if len(urls) >= 2 else urls[0], code=302)

    idx_raw = request.args.get("idx", "0")
    target_url = urls[0]
    if idx_raw.isdigit():
        idx = int(idx_raw)
        if 0 <= idx < len(urls):
            target_url = urls[idx]

    return redirect(target_url, code=302)


@app.route("/redirect")
def redirect_channel():
    target_url = request.args.get("url", "").strip()
    channel_override = request.args.get("channel", "").strip()
    target_slot = request.args.get("target", "").strip()
    debug = request.args.get("debug") == "1"
    force = request.args.get("refresh") == "1"

    if not target_url:
        return jsonify({"error": "url parametresi gerekli"}), 400

    slot_tag = target_slot if target_slot in {"1", "2"} else ""
    is_rectv_scheme = has_rectv_scheme(target_url)
    use_expires_ttl = is_rectv_scheme or is_rectv_url(target_url)

    parsed = urlparse(target_url)
    qs = parse_qs(parsed.query)
    channel_hint = channel_override or (qs.get("channel", [""])[0])
    tokens = normalize_tokens(channel_hint)

    cache_key = f"{'rectv' if is_rectv_scheme else 'url'}||{target_url}||{norm_tr(channel_hint)}||{slot_tag}"
    now_dt = now_tr()
    now_ts = now_dt.timestamp()

    if not force:
        with _LOCK:
            cached = _URL_CACHE.get(cache_key)
            if cached and now_ts < cached[0]:
                if debug:
                    return jsonify({
                        "source": "cache_expires" if use_expires_ttl else "cache_30m",
                        "target": slot_tag or "default",
                        "selected": cached[1],
                        "expires_at_tr": datetime.fromtimestamp(cached[0], TR_TZ).isoformat(),
                        "ttl_remaining_sec": int(cached[0] - now_ts),
                    })
                return redirect(cached[1], code=302)

    if is_rectv_scheme:
        hint = target_url.split(":", 1)[-1].lstrip("/") or channel_hint
        raw_urls = _find_rectv_urls_cached(hint)
        if not raw_urls:
            return jsonify({"error": "RecTV kanal cache'inde bulunamadı", "hint": hint}), 404

        urls = list(dict.fromkeys(u.strip() for u in raw_urls if u and u.strip()))
        chosen = urls[1] if (slot_tag == "2" and len(urls) >= 2) else urls[0]
        exp_ts = extract_expires_ts(chosen) or (_RECTV_EXPIRES_TS if _RECTV_EXPIRES_TS > now_ts else next_0300_ts(now_dt))
        set_url_cache(cache_key, chosen, exp_ts)
        if debug:
            return jsonify({
                "source": "rectv_scheme_cache",
                "target": slot_tag or "default",
                "selected": chosen,
                "candidates": urls,
                "expires_at_tr": datetime.fromtimestamp(exp_ts, TR_TZ).isoformat(),
            })
        return redirect(chosen, code=302)

    try:
        html = fetch_html(target_url)
    except requests.RequestException as e:
        if is_rectv_url(target_url):
            raw_urls = _find_rectv_urls_cached(channel_hint or target_url)
            if raw_urls:
                urls = list(dict.fromkeys(u.strip() for u in raw_urls if u and u.strip()))
                chosen = urls[1] if (slot_tag == "2" and len(urls) >= 2) else urls[0]
                exp_ts = extract_expires_ts(chosen) or next_0300_ts(now_dt)
                set_url_cache(cache_key, chosen, exp_ts)
                return redirect(chosen, code=302)
        return jsonify({"error": f"İçerik alınamadı: {e}"}), 502

    src_set = set(extract_src_m3u8(html, target_url))
    m3u8_candidates = list(dict.fromkeys(clean_url(m) for m in M3U8_RE.findall(html)))

    soup = BeautifulSoup(html, "html.parser")
    sub_links = []
    for tag in soup.find_all(["a", "iframe", "button", "div", "li"]):
        text_blob = " ".join(
            filter(
                None,
                [
                    tag.get_text(" ", strip=True),
                    tag.get("title"),
                    tag.get("data-channel"),
                    tag.get("data-name"),
                ],
            )
        ).lower()
        raw_link = (
            tag.get("href")
            or tag.get("data-url")
            or tag.get("data-src")
            or tag.get("data-href")
        )
        if not raw_link:
            continue
        full_link = urljoin(target_url, str(raw_link))
        link_score = sum(
            15 for t in tokens if len(t) >= 3 and (t in text_blob or t in full_link.lower())
        )
        if link_score > 0 and full_link != target_url:
            sub_links.append((link_score, full_link))

    sub_links.sort(key=lambda x: x[0], reverse=True)
    for _, sub_url in sub_links[:2]:
        try:
            sub_html = fetch_html(sub_url, referer=target_url)
            for m in M3U8_RE.findall(sub_html):
                cleaned = clean_url(m)
                if cleaned not in m3u8_candidates:
                    m3u8_candidates.append(cleaned)
        except requests.RequestException:
            continue

    if m3u8_candidates:
        ranked = sorted(
            m3u8_candidates,
            key=lambda u: score_m3u8(u, tokens, channel_hint, bonus=25 if u in src_set else 0),
            reverse=True,
        )
        chosen = ranked[1] if (slot_tag == "2" and len(ranked) >= 2) else ranked[0]
        exp_ts = (
            extract_expires_ts(chosen) or next_0300_ts(now_dt)
            if use_expires_ttl
            else now_ts + RECTV_CFG["url_cache_ttl_sec"]
        )
        set_url_cache(cache_key, chosen, exp_ts)
        if debug:
            return jsonify({
                "source": "regex_findall",
                "target": slot_tag or "default",
                "selected": chosen,
                "expires_at_tr": datetime.fromtimestamp(exp_ts, TR_TZ).isoformat(),
                "candidates": ranked,
            })
        return redirect(chosen, code=302)

    raw_urls = _find_rectv_urls_cached(channel_hint or target_url)
    if raw_urls:
        urls = list(dict.fromkeys(u.strip() for u in raw_urls if u and u.strip()))
        chosen = urls[1] if (slot_tag == "2" and len(urls) >= 2) else urls[0]
        exp_ts = extract_expires_ts(chosen) or next_0300_ts(now_dt)
        set_url_cache(cache_key, chosen, exp_ts)
        if debug:
            return jsonify({
                "source": "rectv_fallback",
                "target": slot_tag or "default",
                "selected": chosen,
                "candidates": urls,
                "expires_at_tr": datetime.fromtimestamp(exp_ts, TR_TZ).isoformat(),
            })
        return redirect(chosen, code=302)

    return jsonify({"error": "M3U8 bulunamadı", "tokens": tokens}), 404


@app.route("/playlist", methods=["GET", "HEAD"])
def playlist_proxy():
    target_url = request.args.get("url", "").strip()
    if not target_url:
        return jsonify({"error": "url parametresi gerekli"}), 400

    parsed = urlparse(target_url)
    origin = f"{parsed.scheme}://{parsed.netloc}" if parsed.scheme and parsed.netloc else ""

    try:
        content = fetch_html(target_url, referer=origin + "/" if origin else None)
    except requests.RequestException as e:
        return jsonify({"error": f"İçerik alınamadı: {e}"}), 502

    body = content if "#EXTINF" in content else "#EXTM3U\n"

    return app.response_class(
        response=body,
        status=200,
        mimetype="application/vnd.apple.mpegurl",
        headers={"Content-Type": "application/vnd.apple.mpegurl; charset=utf-8"},
    )


@app.route("/rectv/refresh", methods=["GET", "POST"])
def rectv_refresh():
    try:
        base, exported = sync_rectv_channels(force=True)
    except Exception as e:
        return jsonify({
            "ok": False,
            "error": str(e),
            "channels": len(_STREAM_MAP),
            "expires_at_tr": datetime.fromtimestamp(_RECTV_EXPIRES_TS, TR_TZ).isoformat() if _RECTV_EXPIRES_TS else None,
        }), 502

    with _LOCK:
        _URL_CACHE.clear()
    _WAKE_EVENT.set()
    return jsonify({
        "ok": True,
        "base": base,
        "exported": exported,
        "channels": len(_STREAM_MAP),
        "expires_at_tr": datetime.fromtimestamp(_RECTV_EXPIRES_TS, TR_TZ).isoformat() if _RECTV_EXPIRES_TS else None,
        "next_refresh_at_tr": _NEXT_REFRESH_AT.isoformat() if _NEXT_REFRESH_AT else None,
    })


@app.route("/status", methods=["GET"])
def status_info():
    now_ts = now_tr().timestamp()
    with _LOCK:
        active_urls = {
            k: {
                "expires_at_tr": datetime.fromtimestamp(v[0], TR_TZ).isoformat(),
                "ttl_remaining_sec": max(0, int(v[0] - now_ts)),
            }
            for k, v in _URL_CACHE.items()
            if now_ts < v[0]
        }
    return jsonify({
        "now_tr": now_tr().isoformat(),
        "rectv_base": _LAST_SYNC_BASE,
        "rectv_channels": len(_STREAM_MAP),
        "rectv_exported": _LAST_EXPORTED,
        "rectv_expires_at_tr": datetime.fromtimestamp(_RECTV_EXPIRES_TS, TR_TZ).isoformat() if _RECTV_EXPIRES_TS else None,
        "next_refresh_at_tr": _NEXT_REFRESH_AT.isoformat() if _NEXT_REFRESH_AT else None,
        "active_url_cache_count": len(active_urls),
        "active_url_cache": active_urls,
    })


@app.route("/dsmart/<tvg_id>", methods=["GET", "HEAD"])
def dsmart_route(tvg_id: str):
    tvg_id_pattern = re.compile(r'tvg-id=["\']?([^"\'\s,]+)["\']?', re.IGNORECASE)
    tvg_name_pattern = re.compile(r'tvg-name=["\']?([^"\']+)["\']?', re.IGNORECASE)
    cfg = {
        "playlist_urls": [
            "http://87.121.104.29:1071/patronyt.m3u",
            "https://tv-m3u8.onrender.com/playlist?url=http://87.121.104.29:1071/patronyt.m3u",
        ],
        "primary_base": "https://dsmart-new-live.ercdn.net/",
        "fallback_bases": [
            "https://demiroren.daioncdn.net/",
            "https://dsmartgo.daioncdn.net/",
        ],
        "allowed_tokens": ("dsmart-new-live.ercdn.net", "ercdn.net", "daioncdn.net", "dsmart"),
        "max_workers": 8,
        "playlist_timeout": 3.5,
        "probe_timeout": 3.5,
    }

    def next_stream_line(lines: list[str], start_idx: int) -> str | None:
        for j in range(start_idx + 1, len(lines)):
            next_line = lines[j].strip()
            if next_line and not next_line.startswith("#"):
                return next_line
        return None

    def find_stream_url_by_tvg_id(m3u_content: str, target_tvg_id: str) -> str | None:
        lines = m3u_content.splitlines()
        target = target_tvg_id.strip().lower()
        target_compact = re.sub(r"[^a-z0-9]+", "", norm_tr(target_tvg_id))

        for i, line in enumerate(lines):
            if line.startswith("#EXTINF"):
                match = tvg_id_pattern.search(line)
                if match and match.group(1).strip().lower() == target:
                    u = next_stream_line(lines, i)
                    if u:
                        return u

        for i, line in enumerate(lines):
            if not line.startswith("#EXTINF"):
                continue
            m_id = tvg_id_pattern.search(line)
            m_name = tvg_name_pattern.search(line)
            haystack_raw = " ".join(
                filter(None, [m_id.group(1) if m_id else "", m_name.group(1) if m_name else "", line])
            )
            haystack_compact = re.sub(r"[^a-z0-9]+", "", norm_tr(haystack_raw))
            if target_compact and target_compact in haystack_compact:
                u = next_stream_line(lines, i)
                if u:
                    return u

        return None

    def resolve_redirect_url(url: str) -> tuple[str, str]:
        p = urlparse(url)
        hdrs = {**HEADERS, "Referer": f"{p.scheme}://{p.netloc}/" if p.scheme and p.netloc else ""}
        try:
            r = requests.get(url, headers=hdrs, timeout=5, verify=False, allow_redirects=False)
            loc = (r.headers.get("Location") or "").strip()
            if r.status_code in (301, 302, 303, 307, 308) and loc:
                resolved = urljoin(url, loc)
                try:
                    r2 = requests.get(resolved, headers=hdrs, timeout=5, verify=False, allow_redirects=True)
                    return (r2.url or resolved), r2.text
                except requests.RequestException:
                    return resolved, ""
        except requests.RequestException:
            pass
        try:
            r = requests.get(url, headers=hdrs, timeout=5, verify=False, allow_redirects=True)
            return (r.url or url), r.text
        except requests.RequestException:
            return url, ""

    def join_base(base: str, url_or_path: str) -> str:
        root = base.rstrip("/") + "/"
        if url_or_path.startswith(("http://", "https://")):
            p = urlparse(url_or_path)
            tail = p.path.lstrip("/") + (f"?{p.query}" if p.query else "")
            return urljoin(root, tail)
        return urljoin(root, url_or_path.lstrip("/"))

    def master_candidates_from_url(url: str) -> list[str]:
        p = urlparse(url)
        parts = [seg for seg in p.path.split("/") if seg]
        if not parts:
            return [url]
        query = f"?{p.query}" if p.query else ""
        candidates: list[str] = []

        if "master" in parts[-1].lower():
            candidates.append(url)

        for depth in (1, 2):
            if len(parts) > depth:
                prefix = "/".join(parts[:-depth])
                for name in ("master.m3u8", "playlist.m3u8", "index.m3u8"):
                    candidates.append(f"{p.scheme}://{p.netloc}/{prefix}/{name}{query}")

        last = parts[-1]
        cleaned = re.sub(r"(?:_|-)?(?:2160p|1080p|720p|480p|360p|chunklist|media).*$", "", last, flags=re.I)
        if cleaned and len(parts) > 1:
            prefix = "/".join(parts[:-1])
            for suffix in ("_master.m3u8", ".m3u8"):
                candidates.append(f"{p.scheme}://{p.netloc}/{prefix}/{cleaned}{suffix}{query}")

        candidates.append(url)
        return list(dict.fromkeys(candidates))

    def probe_master(url: str, referer: str) -> tuple[str, str] | None:
        parsed = urlparse(url)
        origin = f"{parsed.scheme}://{parsed.netloc}" if parsed.scheme and parsed.netloc else ""
        hdrs = {**HEADERS, "Referer": referer}
        if origin:
            hdrs["Origin"] = origin
        try:
            r = requests.get(url, headers=hdrs, timeout=cfg["probe_timeout"], verify=False, allow_redirects=True)
            txt = r.text or ""
            if r.status_code == 200 and "#EXT-X-STREAM-INF" in txt:
                return (r.url or url, txt)
        except requests.RequestException:
            return None
        return None

    def pool_first_master(urls: list[str], referer: str) -> tuple[str, str] | None:
        unique_urls = list(dict.fromkeys(u for u in urls if u))
        if not unique_urls:
            return None
        workers = min(cfg["max_workers"], len(unique_urls))
        with ThreadPoolExecutor(max_workers=workers) as pool:
            future_to_idx = {pool.submit(probe_master, u, referer): idx for idx, u in enumerate(unique_urls)}
            best_idx: int | None = None
            best_pair: tuple[str, str] | None = None
            for fut in as_completed(future_to_idx):
                idx = future_to_idx[fut]
                res = fut.result()
                if res and (best_idx is None or idx < best_idx):
                    best_idx = idx
                    best_pair = res
                    if best_idx == 0:
                        break
            return best_pair

    def _rewrite_uri_attr(line: str, base_url: str, wrap: bool = True) -> str:
        def _repl(m):
            q = m.group(1)
            raw_uri = m.group(2).strip()
            joined = clean_url(urljoin(base_url, raw_uri))
            if wrap:
                joined = _wrap_segment_url(joined)
            return f"URI={q}{joined}{q}"

        return re.sub(r'URI=(["\'])([^"\']+)\1', _repl, line)

    def build_master_m3u8(master_url: str, raw_manifest: str) -> str:
        text = (raw_manifest or "").strip()
        if "#EXT-X-STREAM-INF" in text:
            lines = text.splitlines()
            out: list[str] = []
            i = 0
            while i < len(lines):
                line = lines[i].strip()
                if line.startswith("#EXT-X-STREAM-INF"):
                    out.append(line)
                    j = i + 1
                    while j < len(lines) and (not lines[j].strip() or lines[j].strip().startswith("#")):
                        tag_line = lines[j].strip()
                        if tag_line.startswith("#"):
                            out.append(_rewrite_uri_attr(tag_line, master_url, wrap=True))
                        j += 1
                    if j < len(lines):
                        variant_url = clean_url(urljoin(master_url, lines[j].strip()))
                        out.append(_wrap_segment_url(variant_url))
                        i = j + 1
                        continue
                elif line.startswith("#"):
                    out.append(_rewrite_uri_attr(line, master_url, wrap=True))
                else:
                    out.append(line)
                i += 1
            return "\n".join(out).strip() + "\n"

        return (
            "#EXTM3U\n"
            "#EXT-X-VERSION:3\n"
            "#EXT-X-STREAM-INF:BANDWIDTH=6000000,RESOLUTION=1920x1080\n"
            f"{_wrap_segment_url(master_url)}\n"
        )

    def m3u8_response(body: str):
        return app.response_class(
            response=body,
            status=200,
            mimetype="application/vnd.apple.mpegurl",
            headers={
                "Content-Type": "application/vnd.apple.mpegurl; charset=utf-8",
                "Cache-Control": "no-store",
                "Access-Control-Allow-Origin": "*",
            },
        )

    clean_tvg = tvg_id.strip()
    if clean_tvg.lower().endswith(".m3u8"):
        clean_tvg = clean_tvg[:-5]
    if not clean_tvg:
        return jsonify({"error": "tvg-id gerekli"}), 400

    playlist_override = request.args.get("playlist", "").strip()
    force = request.args.get("refresh") == "1"
    debug = request.args.get("debug") == "1"

    cache_key = f"dsmart_master_m3u8||{norm_tr(clean_tvg)}||{playlist_override}"
    now_dt = now_tr()
    now_ts = now_dt.timestamp()

    if not force:
        with _LOCK:
            cached = _URL_CACHE.get(cache_key)
            if cached and now_ts < cached[0]:
                master_url, raw_master = cached[1], (cached[2] if len(cached) > 2 else "")
                if not raw_master:
                    found_m = pool_first_master(master_candidates_from_url(master_url), referer=master_url)
                    if found_m:
                        master_url, raw_master = found_m
                body = build_master_m3u8(master_url, raw_master)
                if debug:
                    return jsonify({
                        "source": "cache",
                        "tvg_id": clean_tvg,
                        "master_url": master_url,
                        "expires_at_tr": datetime.fromtimestamp(cached[0], TR_TZ).isoformat(),
                    })
                return m3u8_response(body)

    initial_url: str | None = None
    last_content = ""
    used_playlist = ""
    sources = [playlist_override] if playlist_override else cfg["playlist_urls"]
    for src_url in sources:
        try:
            p = urlparse(src_url)
            hdrs = {**HEADERS, "Referer": f"{p.scheme}://{p.netloc}/" if p.scheme and p.netloc else ""}
            r = requests.get(src_url, headers=hdrs, timeout=cfg["playlist_timeout"], verify=False, allow_redirects=True)
            content = r.text or ""
            last_content = content
            used_playlist = src_url
        except requests.RequestException:
            continue

        if "#EXTINF" not in content:
            continue

        found = find_stream_url_by_tvg_id(content, clean_tvg)
        if found:
            initial_url = clean_url(found)
            break

    if not initial_url:
        return jsonify({
            "error": "M3U icinde tvg-id yayin URL'si bulunamadi",
            "tvg_id": clean_tvg,
            "used_playlist": used_playlist,
            "content_len": len(last_content),
        }), 404

    resolved_url, manifest_text = resolve_redirect_url(initial_url)
    if not any(tok in resolved_url.lower() for tok in cfg["allowed_tokens"]) and not any(
        tok in initial_url.lower() for tok in cfg["allowed_tokens"]
    ):
        return jsonify({
            "error": "URL D-Smart/CDN domaini icermiyor",
            "tvg_id": clean_tvg,
            "initial_url": initial_url,
            "resolved_url": resolved_url,
        }), 422

    candidate_urls: list[str] = []
    if "#EXT-X-STREAM-INF" in (manifest_text or ""):
        candidate_urls.append(resolved_url)
    candidate_urls.extend(master_candidates_from_url(resolved_url))

    for base in (cfg["primary_base"], *cfg["fallback_bases"]):
        candidate_urls.extend(master_candidates_from_url(join_base(base, resolved_url)))

    matched = pool_first_master(candidate_urls, referer=resolved_url)
    if matched:
        master_url, master_manifest = matched
        source = "master_manifest"
    else:
        master_url, master_manifest = resolved_url, manifest_text
        source = "fallback_variant"

    exp_ts = extract_expires_ts(master_url) or (now_ts + RECTV_CFG["url_cache_ttl_sec"])
    with _LOCK:
        _URL_CACHE[cache_key] = (exp_ts, master_url, master_manifest)

    body = build_master_m3u8(master_url, master_manifest)
    if debug:
        return jsonify({
            "source": source,
            "tvg_id": clean_tvg,
            "used_playlist": used_playlist,
            "initial_url": initial_url,
            "resolved_url": resolved_url,
            "master_url": master_url,
            "preview": body[:600],
        })
    return m3u8_response(body)


@app.route("/noproxy-getcontent.m3u8", methods=["GET", "HEAD"])
@app.route("/noproxy-getcontent-m3u8", methods=["GET", "HEAD"])
def noproxy_getcontent_m3u8():
    raw_url = _extract_full_url_param()
    if not raw_url or not raw_url.startswith(("http://", "https://")):
        return jsonify({"error": "gecerli url parametresi gerekli"}), 400

    req_url = _clean_ercdn_query(raw_url)
    parsed = urlparse(req_url)
    referer = f"{parsed.scheme}://{parsed.netloc}/" if parsed.scheme and parsed.netloc else ""
    hdrs = {**HEADERS, "Referer": referer}
    if referer:
        hdrs["Origin"] = referer.rstrip("/")

    m3u8_headers = {
        "Content-Type": "application/vnd.apple.mpegurl; charset=utf-8",
        "Cache-Control": "no-store",
        "Access-Control-Allow-Origin": "*",
    }

    try:
        r = requests.get(
            req_url,
            headers=hdrs,
            timeout=6,
            verify=False,
            allow_redirects=True,
            stream=True,
        )
    except requests.RequestException as exc:
        return jsonify({"error": "kaynak manifest alinamadi", "detail": str(exc)}), 502

    base_url = _clean_ercdn_query(r.url or req_url)
    resp_headers = r.headers
    resp_status = r.status_code

    try:
        raw_chunks = bytearray()
        for part in r.iter_content(chunk_size=65536):
            if not part:
                continue
            raw_chunks.extend(part)
            if len(raw_chunks) > 2_000_000:
                break

        sample = bytes(raw_chunks[:256])
        if _is_html_response(resp_headers, sample) and resp_status not in (401, 403):
            return jsonify({
                "error": "kaynak html sayfa dondurdu",
                "status": resp_status,
                "url": base_url,
            }), 502

        encoding = r.encoding or "utf-8"
        try:
            text = raw_chunks.decode(encoding, errors="replace")
        except LookupError:
            text = raw_chunks.decode("utf-8", errors="replace")
    except Exception as exc:
        body = (
            "#EXTM3U\n"
            "#EXT-X-VERSION:3\n"
            "#EXT-X-STREAM-INF:BANDWIDTH=6000000\n"
            f"{_wrap_segment_url(base_url)}\n"
        )
        return app.response_class(
            response=body,
            status=200,
            mimetype="application/vnd.apple.mpegurl",
            headers={**m3u8_headers, "X-Fallback-Reason": type(exc).__name__},
        )
    finally:
        r.close()

    if "#EXTM3U" in text:
        out_lines: list[str] = []
        for line in text.splitlines():
            s = line.strip()
            if not s:
                out_lines.append("")
                continue
            if s.startswith("#"):
                def _repl_uri(m):
                    q = m.group(1)
                    joined_uri = _clean_ercdn_query(urljoin(base_url, clean_url(m.group(2).strip())))
                    return f"URI={q}{_wrap_segment_url(joined_uri)}{q}"

                out_lines.append(re.sub(r'URI=(["\'])([^"\']+)\1', _repl_uri, s))
            else:
                joined_url = _clean_ercdn_query(urljoin(base_url, clean_url(s)))
                out_lines.append(_wrap_segment_url(joined_url))
        body = "\n".join(out_lines).strip() + "\n"
        status_code = 200 if resp_status == 200 else resp_status
    elif _is_octet_stream(resp_headers) or _is_media_format(base_url, resp_headers, allow_octet_stream=True):
        body = (
            "#EXTM3U\n"
            "#EXT-X-VERSION:3\n"
            "#EXT-X-STREAM-INF:BANDWIDTH=6000000\n"
            f"{base_url}\n"
        )
        status_code = 200
    else:
        body = (
            "#EXTM3U\n"
            "#EXT-X-VERSION:3\n"
            "#EXT-X-STREAM-INF:BANDWIDTH=6000000\n"
            f"{_wrap_segment_url(base_url)}\n"
        )
        status_code = 200

    return app.response_class(
        response=body,
        status=status_code,
        mimetype="application/vnd.apple.mpegurl",
        headers=m3u8_headers,
    )


ensure_background_updater()

if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5000, debug=False, use_reloader=False, threaded=True)
