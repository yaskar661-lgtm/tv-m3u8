import hashlib
import hmac
import json
import re
import threading
import time
from typing import Any
from urllib.parse import parse_qs, urljoin, urlparse

import requests
import urllib3
from bs4 import BeautifulSoup
from flask import Flask, jsonify, redirect, request

urllib3.disable_warnings(urllib3.exceptions.InsecureRequestWarning)

app = Flask(__name__)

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
    "cache_ttl_sec": 3600,
    "url_cache_ttl_sec": 1800,
}

_LOCK = threading.Lock()
_URL_CACHE: dict[str, tuple[float, str]] = {}
_RECTV_CACHE: dict[str, list[str]] = {}
_RECTV_EXPIRES_AT: float = 0.0
_RECTV_BASE: str | None = None


def norm_tr(text: str) -> str:
    t = text.lower().replace("ı", "i").replace("İ", "i")
    return re.sub(r"\s+", " ", t).strip()


def clean_url(raw: str) -> str:
    return raw.strip().rstrip("\\,;)\"'")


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


# --- RecTV yardımcı fonksiyonları (yalnızca /redirect fallback & /rectv/refresh) ---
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


def sync_rectv_cache(force: bool = False) -> dict[str, list[str]]:
    global _RECTV_CACHE, _RECTV_EXPIRES_AT, _RECTV_BASE
    now = time.time()
    if not force and _RECTV_CACHE and now < _RECTV_EXPIRES_AT:
        return _RECTV_CACHE

    with _LOCK:
        now = time.time()
        if not force and _RECTV_CACHE and now < _RECTV_EXPIRES_AT:
            return _RECTV_CACHE

        active_base: str | None = None
        rows: list[dict[str, Any]] = []
        probe_path = f"/api/channel/by/filtres/0/0/0/{RECTV_CFG['k1']}/{RECTV_CFG['k2']}/"

        for base in RECTV_CFG["bases"]:
            st, txt = _rectv_signed_get(base, probe_path)
            if st == 200:
                try:
                    parsed = json.loads(txt)
                    if isinstance(parsed, list) and parsed:
                        active_base = base
                        rows.extend(x for x in parsed if isinstance(x, dict))
                        break
                except Exception:
                    continue

        if not active_base:
            return _RECTV_CACHE

        for page in range(1, RECTV_CFG["max_pages"]):
            path = f"/api/channel/by/filtres/0/0/{page}/{RECTV_CFG['k1']}/{RECTV_CFG['k2']}/"
            st, txt = _rectv_signed_get(active_base, path)
            if st != 200:
                break
            try:
                page_rows = json.loads(txt)
            except Exception:
                break
            if not isinstance(page_rows, list) or not page_rows:
                break
            rows.extend(x for x in page_rows if isinstance(x, dict))

        new_map: dict[str, list[str]] = {}
        for item in rows:
            title = str(item.get("title") or "").strip()
            srcs = item.get("sources") or []
            if not title or not isinstance(srcs, list):
                continue
            urls = [
                str(s.get("url") or "").strip()
                for s in srcs
                if isinstance(s, dict) and s.get("url")
            ]
            if urls:
                key = re.sub(r"[^a-z0-9]+", "-", norm_tr(title)).strip("-")
                new_map[key] = urls

        if new_map:
            _RECTV_CACHE = new_map
            _RECTV_BASE = active_base
            _RECTV_EXPIRES_AT = now + RECTV_CFG["cache_ttl_sec"]
        return _RECTV_CACHE


def resolve_rectv_channel(hint: str) -> str | None:
    cache = sync_rectv_cache(force=False)
    if not cache:
        return None
    slug = re.sub(r"-\d+$", "", norm_tr(hint))
    slug = re.sub(r"[^a-z0-9]+", "-", slug).strip("-")
    if slug in cache:
        return cache[slug][0]
    tokens = normalize_tokens(hint)
    for k, urls in cache.items():
        if any(len(t) >= 3 and t in k for t in tokens):
            return urls[0]
    return None


def is_rectv_url(url: str) -> bool:
    u = url.lower()
    if u.startswith(("rectv://", "rectv:")):
        return True
    host = urlparse(url).netloc.lower()
    return any(h in host for h in ("rectv", "prectv"))


@app.route("/redirect")
def redirect_channel():
    target_url = request.args.get("url", "").strip()
    channel_override = request.args.get("channel", "").strip()
    debug = request.args.get("debug") == "1"
    force = request.args.get("refresh") == "1"

    if not target_url:
        return jsonify({"error": "url parametresi gerekli"}), 400

    parsed = urlparse(target_url)
    qs = parse_qs(parsed.query)
    channel_hint = channel_override or (qs.get("channel", [""])[0])
    tokens = normalize_tokens(channel_hint)

    cache_key = f"{target_url}||{norm_tr(channel_hint)}"
    now_ts = time.time()
    if not force:
        with _LOCK:
            cached = _URL_CACHE.get(cache_key)
            if cached and now_ts < cached[0]:
                if debug:
                    return jsonify({"source": "cache", "selected": cached[1]})
                return redirect(cached[1], code=302)

    # Doğrudan rectv:// şeması verildiyse RecTV cache'inden çöz
    if target_url.lower().startswith(("rectv://", "rectv:")):
        hint = target_url.split(":", 1)[-1].lstrip("/") or channel_hint
        rec_url = resolve_rectv_channel(hint)
        if not rec_url:
            return jsonify({"error": "RecTV kanal eşleşmesi bulunamadı", "hint": hint}), 404
        with _LOCK:
            _URL_CACHE[cache_key] = (now_ts + RECTV_CFG["url_cache_ttl_sec"], rec_url)
        if debug:
            return jsonify({"source": "rectv_scheme", "selected": rec_url})
        return redirect(rec_url, code=302)

    try:
        html = fetch_html(target_url)
    except requests.RequestException as e:
        if is_rectv_url(target_url):
            rec_url = resolve_rectv_channel(channel_hint or target_url)
            if rec_url:
                return redirect(rec_url, code=302)
        return jsonify({"error": f"İçerik alınamadı: {e}"}), 502

    # 1. Önce src / data-src üzerinden ara
    src_candidates = extract_src_m3u8(html, target_url)
    if src_candidates:
        ranked_src = sorted(
            src_candidates,
            key=lambda u: score_m3u8(u, tokens, channel_hint, bonus=25),
            reverse=True,
        )
        best = ranked_src[0]
        with _LOCK:
            _URL_CACHE[cache_key] = (now_ts + RECTV_CFG["url_cache_ttl_sec"], best)
        if debug:
            return jsonify({"source": "src", "selected": best, "candidates": ranked_src})
        return redirect(best, code=302)

    # 2. Bulunamazsa ana M3U8_RE + alt sayfa taraması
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
            key=lambda u: score_m3u8(u, tokens, channel_hint, bonus=0),
            reverse=True,
        )
        best = ranked[0]
        with _LOCK:
            _URL_CACHE[cache_key] = (now_ts + RECTV_CFG["url_cache_ttl_sec"], best)
        if debug:
            return jsonify({"source": "regex_fallback", "selected": best, "ranked": ranked})
        return redirect(best, code=302)

    # 3. Son fallback: RecTV cache'inden kanal eşleştir
    rec_url = resolve_rectv_channel(channel_hint or target_url)
    if rec_url:
        with _LOCK:
            _URL_CACHE[cache_key] = (now_ts + RECTV_CFG["url_cache_ttl_sec"], rec_url)
        if debug:
            return jsonify({"source": "rectv_fallback", "selected": rec_url})
        return redirect(rec_url, code=302)

    return jsonify({"error": "M3U8 bulunamadı", "tokens": tokens}), 404


@app.route("/rectv/refresh", methods=["GET", "POST"])
def rectv_refresh():
    data = sync_rectv_cache(force=True)
    with _LOCK:
        _URL_CACHE.clear()
    return jsonify({"ok": True, "base": _RECTV_BASE, "channels": len(data)})


if __name__ == "__main__":
    app.run(host="0.0.0.0", port=5000, debug=True, threaded=True)
