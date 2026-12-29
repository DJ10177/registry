#!/usr/bin/env python3
"""
Wedding registry - the couple adds gifts by pasting product links; guests add gifts to a
cart and check out; paid gifts are marked as bought.

TEST MODE: no real payments are taken. See process_payment() to connect a real provider.

Run:     python wedding_registry.py            (admin + guest page on this computer)
         python wedding_registry.py --share    (also lets phones on your Wi-Fi open the guest page)
Admin:   http://127.0.0.1:8766        (only works on the computer running the app)
Guests:  http://127.0.0.1:8766/registry
Data is saved next to this file (registry.json and a registry_images folder).
Stop with Ctrl+C. Needs Python 3.8+ and nothing else.

ONLINE (for example Render's free tier, whose disk is wiped on every restart):
  set DATABASE_URL to a PostgreSQL connection string and `pip install -r requirements.txt`.
  Data and product images are then stored in that database instead of on disk.
  See DEPLOY.md.
"""
import base64
import collections
import csv
import datetime
import hashlib
import hmac
import html
import io
import ipaddress
import json
import os
import re
import secrets
import socket
import sqlite3
import ssl
import sys
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import uuid
import zipfile
import webbrowser
from html.parser import HTMLParser
from http.cookies import SimpleCookie
from http.server import BaseHTTPRequestHandler, ThreadingHTTPServer
from pathlib import Path



def _arg(name, default):
    if name in sys.argv:
        i = sys.argv.index(name)
        if i + 1 < len(sys.argv):
            return sys.argv[i + 1]
    return default


BRAND = "WishAnywhere"
# >>> FILL IN: where gifts go when a couple chooses WishAnywhere delivery (one line per part).
# Example: "12 Example Road\nSandton\nJohannesburg\nGauteng\n2196". The option stays off while empty.
EVERMORE_ADDRESS = os.environ.get("WR_DELIVERY_ADDRESS", "")
EVERMORE_PHONE = os.environ.get("WR_DELIVERY_PHONE", "")
VOUCHER_PARTNERS = (("Superbalist", "superbalist.com"), ("Incredible Connection", "incredible.co.za"),
                    ("Dial a Bed", "dialabed.co.za"),
                    ("Hirsch's", "hirschs.co.za"), ("Leroy Merlin", "leroymerlin.co.za"), ("Kloppers", "kloppers.co.za"),
                    ("Poetry", "poetrystores.co.za"), ("Nespresso", "nespresso.com"), ("NetFlorist", "netflorist.co.za"))
DIRECT_SHOPS = tuple(host for _, host in VOUCHER_PARTNERS)  # guests pay on this site; every other shop: they buy at the shop
PRICE_HOURS = 24  # re-check each unbought gift's price this often
PRICE_JUMP = 0.4  # a bigger change than this is flagged for the couple, not applied
CRON_KEY = os.environ.get("WR_CRON_KEY", "")  # lets a scheduled task call /api/cron/prices?key=...
HOLD_HOURS = 24  # how long a gift is kept for a guest who has gone to the shop
VOUCHER_RATE, VOUCHER_CAP = 0.05, 15000  # 5% on the first R15 000 of gifts, per voucher shop
HOST = "127.0.0.1"
PORT = int(_arg("--port", os.environ.get("PORT", "8766")))
# Set WR_PUBLIC_URL (for example https://registry.example.com) when the app is online behind HTTPS.
PUBLIC_URL = os.environ.get("WR_PUBLIC_URL", "").rstrip("/")
if not PUBLIC_URL and os.environ.get("RENDER_EXTERNAL_HOSTNAME"):  # set automatically by Render
    PUBLIC_URL = "https://" + os.environ["RENDER_EXTERNAL_HOSTNAME"]
BASE_URL = PUBLIC_URL or f"http://{HOST}:{PORT}"

# Tried in order. Shops often let link-preview bots through when they block browsers
# (and the other way round), so we try a few.
USER_AGENTS = [
    "Mozilla/5.0 (Windows NT 10.0; Win64; x64) AppleWebKit/537.36 (KHTML, like Gecko) "
    "Chrome/124.0.0.0 Safari/537.36",
    "WhatsApp/2.24.8.78 A",
    "facebookexternalhit/1.1 (+http://www.facebook.com/externalhit_uatext.php)",
    "Twitterbot/1.0",
]

BLOCK_WORDS = ("attention required", "just a moment", "access denied", "are you a robot")
VOID_TAGS = frozenset("area base br col embed hr img input link meta param source track wbr".split())


class MetaParser(HTMLParser):
    """Collects <meta> tags, <title>, structured data, and fallback image/price hints."""

    def __init__(self):
        super().__init__(convert_charrefs=True)
        self.meta = {}
        self.title = ""
        self.ldjson = []
        self.scripts = []
        self.link_image = ""
        self.imgs = []
        self._in_title = False
        self._in_ld = False
        self._in_script = False
        self._script_buf = []
        self._script_total = 0
        self._ip_key = None
        self._ip_depth = 0
        self._ip_buf = []
        self._skip_depth = 0

    def handle_starttag(self, tag, attrs):
        a = dict(attrs)
        if tag in ("del", "s", "strike"):
            self._skip_depth += 1
        if tag == "meta":
            key = (a.get("property") or a.get("name") or a.get("itemprop") or "").lower()
            val = a.get("content")
            if key and val and key not in self.meta:
                self.meta[key] = val
        elif tag == "link":
            rel = (a.get("rel") or "").lower().split()
            if "image_src" in rel and a.get("href") and not self.link_image:
                self.link_image = a["href"]
        elif tag == "title":
            self._in_title = True
        elif tag == "script":
            stype = (a.get("type") or "").lower()
            if "ld+json" in stype:
                self._in_ld = True
                self.ldjson.append("")
            elif (not stype or "json" in stype or "javascript" in stype) and self._script_total < 600_000:
                self._in_script = True
                self._script_buf = []
        elif tag == "img" and len(self.imgs) < 40 and self._skip_depth == 0:
            src = (
                a.get("src") or a.get("data-src") or a.get("data-original")
                or a.get("data-lazy-src") or a.get("data-zoom-image") or ""
            ).strip()
            if (not src or src.startswith("data:")) and (a.get("srcset") or a.get("data-srcset")):
                ss = a.get("srcset") or a.get("data-srcset") or ""
                best_u, best_w = "", -1
                for part in ss.split(","):
                    seg = part.strip().split()
                    if not seg:
                        continue
                    try:
                        w = float(re.sub(r"[^\d.]", "", seg[1])) if len(seg) > 1 else 1.0
                    except ValueError:
                        w = 1.0
                    if w >= best_w:
                        best_w, best_u = w, seg[0]
                src = best_u
            if src and not src.startswith("data:"):
                self.imgs.append({
                    "src": src,
                    "w": a.get("width", ""),
                    "h": a.get("height", ""),
                    "cls": a.get("class", ""),
                    "alt": a.get("alt", ""),
                })
        else:
            ip = (a.get("itemprop") or "").lower()
            if ip in ("price", "pricecurrency", "image") and self._skip_depth == 0 and ip not in self.meta:
                val = a.get("content") or a.get("value") or a.get("src") or a.get("href")
                if val and val.strip():
                    self.meta[ip] = val.strip()
                elif ip in ("price", "pricecurrency") and self._ip_key is None and tag not in VOID_TAGS:
                    self._ip_key = ip
                    self._ip_depth = 1
                    self._ip_buf = []
            elif self._ip_key is not None and tag not in VOID_TAGS:
                self._ip_depth += 1

    def handle_endtag(self, tag):
        if tag in ("del", "s", "strike") and self._skip_depth > 0:
            self._skip_depth -= 1
        if tag == "title":
            self._in_title = False
        elif tag == "script":
            if self._in_ld:
                self._in_ld = False
            elif self._in_script:
                self._in_script = False
                txt = "".join(self._script_buf)
                self._script_buf = []
                if txt and ("price" in txt.lower() or "currency" in txt.lower()):
                    self._script_total += len(txt)
                    self.scripts.append(txt[:250_000])
        elif self._ip_key is not None and tag not in VOID_TAGS:
            self._ip_depth -= 1
            if self._ip_depth <= 0:
                val = " ".join("".join(self._ip_buf).split()).strip()
                if val and self._ip_key not in self.meta:
                    self.meta[self._ip_key] = val
                self._ip_key = None
                self._ip_buf = []

    def handle_data(self, data):
        if self._in_title:
            self.title += data
        elif self._in_ld and self.ldjson:
            self.ldjson[-1] += data
        elif self._in_script:
            self._script_buf.append(data)
        elif self._ip_key is not None:
            self._ip_buf.append(data)


CURRENCY_SYMBOLS = {"ZAR": "R", "USD": "$", "EUR": "\u20ac", "GBP": "\u00a3"}


def _walk(obj):
    if isinstance(obj, dict):
        yield obj
        for v in obj.values():
            yield from _walk(v)
    elif isinstance(obj, list):
        for v in obj:
            yield from _walk(v)


def _parse_ld_blocks(blocks):
    for block in blocks:
        for candidate in (block, html.unescape(block)):
            try:
                yield json.loads(candidate, strict=False)
                break
            except ValueError:
                continue


def format_price(amount, currency):
    val, detected_cur = parse_price(str(amount))
    if val is None:
        text = str(amount).strip()
        if not text:
            return ""
        sym = CURRENCY_SYMBOLS.get((currency or "").upper(), currency or "")
        return f"{sym}{text}" if len(sym) == 1 else f"{text} {sym}".strip()
    cur = CURRENCY_SYMBOLS.get((currency or "").upper(), currency or "") or detected_cur
    return money(int(round(val * 100)), cur)


_SCRIPT_PRICE_RES = (
    re.compile(r'"priceCurrency"\s*:\s*"([A-Z]{3})"[^\{\}]{0,160}"(?:low)?[Pp]rice"\s*:\s*"?(\d[\d\s,.]*)"?'),
    re.compile(r'"(?:low)?[Pp]rice"\s*:\s*"?(\d[\d\s,.]*)"?[^\{\}]{0,160}"priceCurrency"\s*:\s*"([A-Z]{3})"'),
    re.compile(r'"(?:selling|current|sale|final|display)_?[Pp]rice"\s*:\s*"?(\d[\d\s,.]*)"?[^\{\}]{0,160}"(?:currency(?:Code)?)"\s*:\s*"([A-Z]{3})"'),
    re.compile(r'"(?:currency(?:Code)?)"\s*:\s*"([A-Z]{3})"[^\{\}]{0,160}"(?:selling|current|sale|final|display)_?[Pp]rice"\s*:\s*"?(\d[\d\s,.]*)"?'),
)


def _twitter_price(m):
    for n in ("1", "2"):
        lbl = (m.get(f"twitter:label{n}") or "").strip().lower()
        val = (m.get(f"twitter:data{n}") or "").strip()
        if lbl in ("price", "cost", "sale price") and val and re.search(r"\d", val):
            return val
    return None


def _offer_price(offer, fallback_cur=None):
    if not isinstance(offer, dict):
        return None
    spec = offer.get("priceSpecification")
    if isinstance(spec, list):
        spec = spec[0] if spec else {}
    if not isinstance(spec, dict):
        spec = {}
    price = offer.get("price")
    if price in (None, "", 0, "0"):
        price = offer.get("lowPrice") or spec.get("price") or spec.get("minPrice") or offer.get("highPrice")
    if price not in (None, "", 0, "0"):
        cur = offer.get("priceCurrency") or spec.get("priceCurrency") or fallback_cur
        if parse_price(str(price))[0] is not None:
            return format_price(price, cur)
    return None


def find_price(parser):
    """Look in live-DOM hints (for SPAs), meta tags, structured product data, and embedded JSON."""
    m = parser.meta
    meta_cur = (
        m.get("product:price:currency")
        or m.get("og:price:currency")
        or m.get("pricecurrency")
    )
    if m.get("wr:spa") == "1" and m.get("wr:price") and parse_price(m["wr:price"])[0] is not None:
        return format_price(m["wr:price"], m.get("wr:currency") or meta_cur)

    amount = (
        m.get("product:price:amount")
        or m.get("og:price:amount")
        or m.get("product:sale_price:amount")
        or m.get("og:price:standard_amount")
        or m.get("price")
        or _twitter_price(m)
    )
    if amount and parse_price(amount)[0] is not None:
        return format_price(amount, meta_cur)

    for data in _parse_ld_blocks(parser.ldjson):
        for d in _walk(data):
            offers = d.get("offers")
            if offers is not None:
                for offer in offers if isinstance(offers, list) else [offers]:
                    res = _offer_price(offer, d.get("priceCurrency"))
                    if res:
                        return res
            otype = d.get("@type")
            if isinstance(otype, list):
                otype = " ".join(str(x) for x in otype)
            if isinstance(otype, str) and "offer" in otype.lower():
                res = _offer_price(d)
                if res:
                    return res

    if m.get("wr:price") and parse_price(m["wr:price"])[0] is not None:
        return format_price(m["wr:price"], m.get("wr:currency") or meta_cur)

    for txt in parser.scripts:
        for idx, rx in enumerate(_SCRIPT_PRICE_RES):
            hit = rx.search(txt)
            if hit:
                g1, g2 = hit.group(1), hit.group(2)
                cur, amt = (g1, g2) if idx in (0, 3) else (g2, g1)
                if parse_price(amt)[0] is not None:
                    return format_price(amt, cur)
    return None


def is_amazon(url):
    host = urllib.parse.urlparse(url).hostname or ""
    return bool(re.search(r"(^|\.)amazon\.[a-z.]+$", host))


def amazon_price(text, url):
    """Amazon has no price meta tags: read the main buy box (never carousels or 'was' prices)."""
    host = urllib.parse.urlparse(url).hostname or ""
    cur = next((c for end, c in ((".co.za", "ZAR"), (".co.uk", "GBP"), (".com", "USD"),
                                 (".de", "EUR"), (".fr", "EUR")) if host.endswith(end)), "")
    for box in ("corePriceDisplay_desktop_feature_div", "corePriceDisplay_mobile_feature_div",
                "corePrice_feature_div", "corePrice_desktop", "apex_desktop"):
        for start in re.finditer(r"""id=["']%s["']""" % box, text):
            chunk = text[start.end():start.end() + 5000]
            for hit in re.finditer(r'class="a-offscreen"[^>]*>([^<]*\d[^<]*)<', chunk):
                if 'data-a-strike="true"' in chunk[max(0, hit.start() - 250):hit.start()]:
                    continue
                shown = html.unescape(hit.group(1)).strip()
                if len(shown) <= 30 and parse_price(shown)[0] is not None:
                    return format_price(shown, None if re.match(r"\D", shown) else cur)
    hit = (re.search(r'"priceAmount"\s*:\s*(\d+(?:\.\d+)?)', text)
           or re.search(r'id="twister-plus-price-data-price"[^>]*value="(\d+(?:\.\d+)?)"', text))
    return format_price(hit.group(1), cur) if hit else None


def is_safe_url(url):
    """http(s) only, and never a private/local address (keeps this tool from probing your network)."""
    try:
        p = urllib.parse.urlparse(url)
        if p.scheme not in ("http", "https") or not p.hostname:
            return False
        for info in socket.getaddrinfo(p.hostname, None):
            ip = ipaddress.ip_address(info[4][0])
            if ip.is_private or ip.is_loopback or ip.is_link_local or ip.is_reserved:
                return False
        return True
    except Exception:
        return False


def _make_ssl_context():
    """Use the certifi CA bundle if installed (fixes 'unable to get local issuer certificate'),
    otherwise Python's normal system certificates."""
    try:
        import certifi
        return ssl.create_default_context(cafile=certifi.where())
    except Exception:
        return ssl.create_default_context()


SSL_CONTEXT = _make_ssl_context()


def fetch(url, ua, accept, referer=None, limit=3_000_000, extra=None, timeout=15):
    headers = {
        "User-Agent": ua,
        "Accept": accept,
        "Accept-Language": "en-ZA,en;q=0.9",
        "Accept-Encoding": "identity",
    }
    if referer:
        headers["Referer"] = referer
    if extra:
        headers.update(extra)
    req = urllib.request.Request(url, headers=headers)
    with urllib.request.urlopen(req, timeout=timeout, context=SSL_CONTEXT) as resp:
        body = resp.read(limit)
        ctype = resp.headers.get("Content-Type", "")
        charset = resp.headers.get_content_charset() or "utf-8"
        return body, ctype, charset, resp.geturl()


def find_ld_image(parser):
    """Picture from the page's structured product data (used when there is no og:image)."""
    for data in _parse_ld_blocks(parser.ldjson):
        for d in _walk(data):
            img = d.get("image") or d.get("thumbnailUrl")
            if isinstance(img, list):
                img = img[0] if img else None
            if isinstance(img, dict):
                img = img.get("url") or img.get("contentUrl") or img.get("@id")
            if isinstance(img, str) and img.strip():
                return img
    return None


def find_ld_name(parser):
    for data in _parse_ld_blocks(parser.ldjson):
        for d in _walk(data):
            if "offers" in d and isinstance(d.get("name"), str) and d["name"].strip():
                return d["name"].strip()
    return ""


def _detect_image_ext(b):
    if len(b) < 12:
        return None
    if b[:2] == b"\xff\xd8":
        return ".jpg"
    if b[:8] == b"\x89PNG\r\n\x1a\n":
        return ".png"
    if b[:4] == b"GIF8":
        return ".gif"
    if b[:4] == b"RIFF" and b[8:12] == b"WEBP":
        return ".webp"
    if b[4:8] == b"ftyp":
        return ".avif"
    return None


def _looks_like_image(b):
    return (b[:2] == b"\xff\xd8" or b[:4] == b"\x89PNG" or b[:4] == b"GIF8"
            or (b[:4] == b"RIFF" and b[8:12] == b"WEBP") or b[4:8] == b"ftyp")


def _clean_url(url):
    p = urllib.parse.urlsplit(url.strip())
    safe = "/:?&=#+%@!$'()*,;-._~[]"
    return urllib.parse.urlunsplit((
        p.scheme, p.netloc,
        urllib.parse.quote(p.path, safe=safe),
        urllib.parse.quote(p.query, safe=safe),
        "",
    ))


def save_image_data(data_url, item_id):
    """Stores a picture the browser extension downloaded for us (as a data: URL)."""
    m = re.match(r"^data:([^;,]+);base64,(.+)$", data_url or "", re.S | re.I)
    if not m:
        return None
    mime = m.group(1).lower()
    try:
        body = base64.b64decode(m.group(2), validate=False)
    except Exception:
        return None
    ext = _detect_image_ext(body) or EXT_BY_TYPE.get(mime)
    if not ext or not (0 < len(body) <= MAX_IMAGE) or not _looks_like_image(body):
        return None
    name = item_id + ext
    image_store(name, body)
    return name


def _pick_best_html_images(imgs):
    scored = []
    for idx, im in enumerate(imgs):
        src = im["src"]
        low = (src + " " + im["cls"]).lower()
        if any(k in low for k in ("logo", "sprite", "icon", "favicon", "avatar", "badge", "payment",
                                  "pixel", "1x1", "spacer", "spinner", "loader")):
            continue
        if re.search(r"\.svg(\?|$)", src, re.I):
            continue
        try:
            w = int(re.sub(r"\D", "", im["w"]) or 0)
            h = int(re.sub(r"\D", "", im["h"]) or 0)
        except ValueError:
            w = h = 0
        if (w and w < 80) or (h and h < 80):
            continue
        score = (w * h) if (w and h) else 40_000
        if any(k in low for k in ("product", "main", "hero", "gallery", "zoom", "pdp", "item")):
            score *= 3
        score -= idx * 500
        scored.append((score, src))
    scored.sort(key=lambda x: x[0], reverse=True)
    return [s for _, s in scored[:5]]


def _preview_from_html(text, final_url, allow_no_image=False):
    """Returns (result_or_None, problem_text, was_blocked)."""
    parser = MetaParser()
    parser.feed(text)
    if parser.meta.get("wr:spa") == "1" and parser.meta.get("wr:title"):
        title = parser.meta["wr:title"].strip()
    else:
        title = (
            parser.meta.get("og:title")
            or parser.meta.get("twitter:title")
            or parser.title
            or find_ld_name(parser)
            or parser.meta.get("wr:title")
            or ""
        ).strip()
    if any(w in title.lower() for w in BLOCK_WORDS):
        return None, "", True

    wr_img = parser.meta.get("wr:image")
    meta_imgs = [
        parser.meta.get(k)
        for k in ("og:image:secure_url", "og:image", "og:image:url", "twitter:image", "twitter:image:src", "image")
        if parser.meta.get(k)
    ]
    if parser.link_image:
        meta_imgs.append(parser.link_image)
    ld_img = find_ld_image(parser)
    dom_imgs = _pick_best_html_images(parser.imgs)

    raw_candidates = []
    if parser.meta.get("wr:spa") == "1" and wr_img:
        raw_candidates.append(wr_img)
    elif wr_img and meta_imgs and re.search(r"logo|placeholder|favicon|default[-_]?og", meta_imgs[0], re.I):
        raw_candidates.append(wr_img)
    raw_candidates.extend(meta_imgs)
    if ld_img:
        raw_candidates.append(ld_img)
    if wr_img:
        raw_candidates.append(wr_img)
    raw_candidates.extend(dom_imgs)

    candidates = []
    seen = set()
    for u in raw_candidates:
        if not u:
            continue
        cleaned = html.unescape(u.strip())
        if not cleaned or cleaned.lower().startswith("data:"):
            continue
        resolved = urllib.parse.urljoin(final_url, cleaned)
        if resolved not in seen:
            seen.add(resolved)
            candidates.append(resolved)

    if not candidates and not allow_no_image:
        return None, "This page did not provide a preview picture.", False
    site = parser.meta.get("og:site_name") or urllib.parse.urlparse(final_url).hostname
    return {
        "image": candidates[0] if candidates else None,
        "alt_images": candidates[1:5],
        "title": title,
        "site": site,
        "price": (amazon_price(text, final_url) if is_amazon(final_url) else None) or find_price(parser),
    }, "", False


def _via_reader(link):
    """Fallback 1: a free page-reader service fetches the page from its own network
    (shops tend to block cloud hosts like Render, but not these)."""
    body, _, charset, _ = fetch(
        "https://r.jina.ai/" + link, USER_AGENTS[0], "text/html,*/*;q=0.8",
        limit=3_000_000, extra={"X-Return-Format": "html"},
    )
    return _preview_from_html(body.decode(charset, errors="replace"), link)


def _via_microlink(link):
    """Fallback 2: Microlink's link-preview API (free tier, optional MICROLINK_KEY)."""
    headers = {"x-api-key": os.environ["MICROLINK_KEY"]} if os.environ.get("MICROLINK_KEY") else None
    api = "https://api.microlink.io/?url=" + urllib.parse.quote(link, safe="")
    body, _, charset, _ = fetch(api, USER_AGENTS[0], "application/json", limit=1_000_000, extra=headers)
    d = json.loads(body.decode(charset, errors="replace")).get("data") or {}
    image = (d.get("image") or {}).get("url")
    if not image:
        return None, "This page did not provide a preview picture.", False
    title = (d.get("title") or "").strip()
    if any(w in title.lower() for w in BLOCK_WORDS):
        return None, "", True
    site = d.get("publisher") or urllib.parse.urlparse(link).hostname
    return {"image": image, "title": title, "site": site, "price": None}, "", False


def _via_allorigins(link):
    """Fallback: free public proxy that fetches the raw page from its own servers."""
    body, _, charset, _ = fetch(
        "https://api.allorigins.win/raw?url=" + urllib.parse.quote(link, safe=""),
        USER_AGENTS[0], "text/html,*/*;q=0.8",
    )
    return _preview_from_html(body.decode(charset, errors="replace"), link)


def _via_scraper(link):
    """Fallback for stubborn shops: ScraperAPI rotates residential IPs and solves bot checks.
    Only used if you set SCRAPER_API_KEY in Render (free plan: ~1000 requests a month)."""
    key = os.environ.get("SCRAPER_API_KEY")
    if not key:
        raise RuntimeError("no SCRAPER_API_KEY set")
    api = ("https://api.scraperapi.com/?api_key=" + urllib.parse.quote(key)
           + "&country_code=za&url=" + urllib.parse.quote(link, safe=""))
    result = (None, "", False)
    # First the plain page; if it has no picture (shop builds its pages with JavaScript),
    # ask ScraperAPI to run the page in a real browser (slower, uses more of your allowance).
    for extra_q, wait in (("", 30), ("&render=true", 70)):
        body, _, charset, _ = fetch(api + extra_q, USER_AGENTS[0], "text/html,*/*;q=0.8",
                                    limit=3_000_000, timeout=wait)
        result = _preview_from_html(body.decode(charset, errors="replace"), link)
        if result[0]:
            return result
    return result


def get_preview(link, note=None):
    if not is_safe_url(link):
        return {"error": "That doesn't look like a valid web link."}

    last_problem = "Could not read that page."
    blocked = False
    attempts = [note] if note else []
    backup = None

    # 1) Ask the shop directly (works for shops that don't block cloud servers).
    for ua in USER_AGENTS:
        try:
            body, _, charset, final_url = fetch(
                link, ua, "text/html,application/xhtml+xml,*/*;q=0.8"
            )
        except urllib.error.HTTPError as e:
            if e.code in (403, 429, 503):
                blocked = True
            last_problem = f"The shop answered with error {e.code}."
            attempts.append(f"direct {e.code}")
            continue
        except Exception as e:
            print(f"[preview] {link} failed with {type(e).__name__}: {e}")
            last_problem = "Could not reach that page. Check the link and your connection."
            attempts.append(f"direct {type(e).__name__}")
            continue
        result, problem, was_blocked = _preview_from_html(body.decode(charset, errors="replace"), final_url)
        if result:
            if result.get("price") or not is_amazon(link):
                return result
            backup = backup or result
        attempts.append("direct blockpage" if was_blocked else "direct nopicture")
        blocked = blocked or was_blocked
        last_problem = problem or last_problem

    # 2) Shop refused us (typical from Render's datacentre IPs): go through a fallback.
    for name, getter in (("scraper", _via_scraper), ("reader", _via_reader),
                         ("microlink", _via_microlink), ("allorigins", _via_allorigins)):
        try:
            result, problem, was_blocked = getter(link)
        except urllib.error.HTTPError as e:
            attempts.append(f"{name} {e.code}")
            print(f"[preview] fallback {name} failed for {link}: HTTP {e.code}")
            continue
        except Exception as e:
            attempts.append(f"{name} {type(e).__name__}")
            print(f"[preview] fallback {name} failed for {link}: {type(e).__name__}: {e}")
            continue
        if result:
            if result.get("price") or not is_amazon(link):
                print(f"[preview] {link} recovered via {name}")
                return result
            backup = backup or result
        attempts.append(f"{name} blockpage" if was_blocked else f"{name} nopicture")

    if backup:
        return backup
    detail = " | ".join(attempts)
    print(f"[preview] ALL METHODS FAILED for {link}: {detail}")
    if blocked:
        return {"error": f"Build 5: every route to this shop was refused ({detail}). "
                         "See the troubleshooting notes for the next step."}
    return {"error": f"{last_problem} (Build 5: {detail})"}


APP_DIR = Path(__file__).resolve().parent
DATA_FILE = APP_DIR / "registry.json"
IMG_DIR = APP_DIR / "registry_images"
PURCHASE_DB = APP_DIR / "purchases.db"
LOCK = threading.Lock()
RATE_LOCK = threading.Lock()
RATE = {}
MAX_IMAGE = 8_000_000
SHARE = "--share" in sys.argv
BIND = _arg("--host", "0.0.0.0" if (SHARE or PUBLIC_URL) else HOST)

EXT_BY_TYPE = {
    "image/jpeg": ".jpg", "image/jpg": ".jpg", "image/png": ".png",
    "image/webp": ".webp", "image/gif": ".gif", "image/avif": ".avif",
}
TYPE_BY_EXT = {v: k for k, v in EXT_BY_TYPE.items() if k != "image/jpg"}
CURRENCY_ALIASES = {"ZAR": "R", "USD": "$", "EUR": "\u20ac", "GBP": "\u00a3"}

# ---------------------------------------------------------------------------
# Storage backends
#   DATABASE_URL set    -> everything (accounts, registries, orders, product images) lives
#                          in PostgreSQL. Use this online, where the server's disk is wiped
#                          on restart (for example Render's free tier).
#   DATABASE_URL empty  -> registry.json and registry_images/ next to this file (local use).
# ---------------------------------------------------------------------------
DATABASE_URL = os.environ.get("DATABASE_URL", "").strip()
USE_DB = bool(DATABASE_URL)
_pg = None  # the psycopg module, imported only when a database is used


def _db_run(work):
    """Run work(connection) on a short-lived connection and commit.

    A fresh connection per operation keeps things simple and avoids stale connections when
    a serverless database (such as Neon) has gone to sleep. Retries ride out a cold start.
    """
    last = None
    for attempt in range(3):
        try:
            with _pg.connect(DATABASE_URL, connect_timeout=20, prepare_threshold=None) as conn:
                return work(conn)
        except _pg.OperationalError as e:
            last = e
            time.sleep(1.5 * (attempt + 1))
    raise last


def init_storage():
    """Called once at start-up: load the driver, check the connection, create the tables."""
    global _pg
    if not USE_DB:
        return
    try:
        import psycopg
    except ImportError:
        raise RuntimeError("DATABASE_URL is set but 'psycopg' is not installed. "
                           "Run: pip install -r requirements.txt")
    _pg = psycopg

    def make(conn):
        conn.execute("CREATE TABLE IF NOT EXISTS kv (key text PRIMARY KEY, value text NOT NULL)")
        conn.execute("CREATE TABLE IF NOT EXISTS images (name text PRIMARY KEY, data bytea NOT NULL)")
        conn.execute(PURCHASES_TABLE)

    _db_run(make)


def _db_read_data():
    def work(conn):
        row = conn.execute("SELECT value FROM kv WHERE key = 'data'").fetchone()
        return row[0] if row else None
    return _db_run(work)


def _db_write_data(text, purchases=()):
    def work(conn):
        conn.execute(
            "INSERT INTO kv (key, value) VALUES ('data', %s) "
            "ON CONFLICT (key) DO UPDATE SET value = EXCLUDED.value", (text,))
        # Same transaction: a purchase is never saved without its log row, or the other way round.
        if purchases:
            with conn.cursor() as cur:
                cur.executemany(_insert_purchase("%s"), purchases)
    _db_run(work)


# ---------------------------------------------------------------------------
# PURCHASE LOG: one row per gift bought, in the "purchases" table.
#   With DATABASE_URL: in your PostgreSQL database. Without it: in purchases.db (SQLite).
# Rows are only ever added, so the history stays even if a gift is later marked as available.
# through_site = true means the guest paid on this site (voucher shops).
# ---------------------------------------------------------------------------
PURCHASE_COLS = ("order_ref", "item_id", "bought_at", "registry_id", "registry_slug", "couple",
                 "item_title", "item_url", "shop", "amount_cents", "currency", "through_site",
                 "voucher_shop", "voucher_cents", "guest_name", "guest_email", "message",
                 "payment", "status")
PURCHASES_TABLE = """CREATE TABLE IF NOT EXISTS purchases (
    order_ref text NOT NULL, item_id text NOT NULL, bought_at timestamptz NOT NULL,
    registry_id text NOT NULL, registry_slug text, couple text,
    item_title text, item_url text, shop text,
    amount_cents bigint NOT NULL, currency text, through_site boolean NOT NULL,
    voucher_shop text, voucher_cents bigint NOT NULL,
    guest_name text, guest_email text, message text, payment text, status text,
    PRIMARY KEY (order_ref, item_id))"""


def _insert_purchase(mark):
    return (f"INSERT INTO purchases ({', '.join(PURCHASE_COLS)}) "
            f"VALUES ({', '.join([mark] * len(PURCHASE_COLS))}) ON CONFLICT (order_ref, item_id) DO NOTHING")


def purchase_rows(r):
    """Every gift in this registry's orders, as rows for the purchases table.

    The voucher amount follows vouchers(): VOUCHER_RATE of each shop's gifts, up to VOUCHER_CAP.
    """
    rows, spent = [], {}
    by_id = {i["id"]: i for i in r["items"]}
    for o in r["orders"]:
        direct = bool(o.get("direct"))
        for i in o["items"]:
            item = by_id.get(i["id"], {})  # may have been removed from the registry since
            url = item.get("url", "")
            cents = int(i.get("cents", round(o["total_cents"] / len(o["items"]))))
            partner, earned = "", 0
            if direct and o.get("currency") == "R":
                partner = i.get("shop", "Superbalist")
                if partner:
                    before = spent.get(partner, 0)
                    spent[partner] = before + cents
                    cap = VOUCHER_CAP * 100
                    earned = (int(round(min(before + cents, cap) * VOUCHER_RATE))
                              - int(round(min(before, cap) * VOUCHER_RATE)))
            shop = partner or item.get("site") or urllib.parse.urlparse(url).hostname or ""
            rows.append((o["ref"], i["id"], o["time"], r["id"], r.get("slug", ""), r.get("names", ""),
                         i.get("title", ""), url, shop, cents, o.get("currency", ""), direct,
                         partner, earned, o.get("guest", ""), o.get("email", ""), o.get("message", ""),
                         o.get("payment", ""), o.get("status", "")))
    return rows


def _log_purchases_local(rows):
    conn = sqlite3.connect(str(PURCHASE_DB), timeout=10)
    try:
        with conn:
            conn.execute(PURCHASES_TABLE)
            conn.executemany(_insert_purchase("?"), rows)
    finally:
        conn.close()
    try:
        os.chmod(PURCHASE_DB, 0o600)  # guest names and emails: keep it private to you
    except OSError:
        pass


def sync_purchase_log():
    """At start-up: add any earlier order that is not in the purchases table yet."""
    rows = [row for r in load_data()["registries"] for row in purchase_rows(r)]
    if USE_DB:
        def work(conn):
            with conn.cursor() as cur:
                cur.executemany(_insert_purchase("%s"), rows)
        if rows:
            _db_run(work)
    else:
        _log_purchases_local(rows)


def image_store(name, body):
    if USE_DB:
        def work(conn):
            conn.execute(
                "INSERT INTO images (name, data) VALUES (%s, %s) "
                "ON CONFLICT (name) DO UPDATE SET data = EXCLUDED.data", (name, body))
        _db_run(work)
    else:
        IMG_DIR.mkdir(exist_ok=True)
        (IMG_DIR / name).write_bytes(body)


def image_load(name):
    """The image's bytes, or None if there is no such image."""
    if USE_DB:
        def work(conn):
            row = conn.execute("SELECT data FROM images WHERE name = %s", (name,)).fetchone()
            return bytes(row[0]) if row else None
        return _db_run(work)
    try:
        return (IMG_DIR / name).read_bytes()
    except OSError:
        return None


def image_delete(name):
    if USE_DB:
        _db_run(lambda conn: conn.execute("DELETE FROM images WHERE name = %s", (name,)))
    else:
        try:
            (IMG_DIR / name).unlink()
        except OSError:
            pass


def migrate_to_db():
    """One-off: copy a local registry.json and registry_images/ into the database."""
    if not USE_DB:
        print("Set DATABASE_URL first (see DEPLOY.md), then run this again.")
        return
    init_storage()
    if not DATA_FILE.exists():
        print(f"Nothing to migrate: {DATA_FILE} does not exist.")
        return
    existing = _db_read_data()
    if existing and existing.strip() not in ("", "{}") and "--force" not in sys.argv:
        print("The database already contains data, so nothing was copied.")
        print("Add --force to replace it with your local registry.json.")
        return
    text = DATA_FILE.read_text(encoding="utf-8")
    json.loads(text)  # make sure it is valid before storing it
    _db_write_data(text)
    sync_purchase_log()
    count = 0
    if IMG_DIR.is_dir():
        for f in sorted(IMG_DIR.iterdir()):
            if f.is_file() and f.suffix.lower() in TYPE_BY_EXT:
                image_store(f.name, f.read_bytes())
                count += 1
    print(f"Copied registry.json and {count} image(s) into the database.")


# ---------------------------------------------------------------------------
# TEST MODE PAYMENTS
# Only these fake card numbers are accepted and nothing about the card is stored
# except its brand and last 4 digits. To take real payments, replace
# process_payment() with a call to a payment provider (for example PayFast,
# Yoco, Peach Payments or Stripe), using their hosted checkout so that card
# details never touch this server.
# ---------------------------------------------------------------------------
TEST_CARDS = {
    "4242424242424242": ("Visa", None),
    "5555555555554444": ("Mastercard", None),
    "4000000000000002": ("Visa", "Your card was declined. (This test card always declines.)"),
}


def process_payment(number, expiry, cvc, cents, currency):
    number = "".join(ch for ch in str(number) if ch.isdigit())
    if number not in TEST_CARDS:
        return {"error": "Test mode only accepts the test cards shown. No real payment is taken."}
    try:
        mm, yy = str(expiry).split("/")
        mm, yy = int(mm), 2000 + int(yy)
        if not 1 <= mm <= 12:
            raise ValueError
    except ValueError:
        return {"error": "Enter the expiry date as MM/YY."}
    now = datetime.datetime.now()
    if (yy, mm) < (now.year, now.month):
        return {"error": "That card has expired."}
    cvc = str(cvc)
    if not (cvc.isdigit() and len(cvc) in (3, 4)):
        return {"error": "Enter the 3 or 4 digit security code."}
    brand, decline = TEST_CARDS[number]
    if decline:
        return {"error": decline}
    return {"ok": True, "brand": brand, "last4": number[-4:]}


# ---------------------------------------------------------------------------
# Prices
# ---------------------------------------------------------------------------

def parse_price(text):
    """'R1 299' -> (1299.0, 'R'); '$249.50' -> (249.5, '$'); unparsable -> (None, '')."""
    text = (text or "").strip()
    if not re.search(r"\d", text):
        return None, ""
    cur = re.sub(r"[\d.,\s]+", "", text).strip()
    cur = CURRENCY_ALIASES.get(cur.upper(), cur)
    num = re.sub(r"[^\d.,]", "", text)
    if "," in num and "." in num:
        dec = "," if num.rfind(",") > num.rfind(".") else "."
        thou = "." if dec == "," else ","
        num = num.replace(thou, "").replace(dec, ".")
    elif "," in num:
        num = num.replace(",", ".") if re.search(r",\d{2}$", num) else num.replace(",", "")
    if num.count(".") > 1:
        head, _, tail = num.rpartition(".")
        num = head.replace(".", "") + "." + tail
    try:
        value = float(num)
    except ValueError:
        return None, cur
    return (value if value > 0 else None), cur


def money(cents, cur):
    value = cents / 100
    text = f"{value:,.0f}" if cents % 100 == 0 else f"{value:,.2f}"
    if cur == "R":
        text = text.replace(",", " ")
    if not cur:
        return text
    return f"{cur}{text}" if len(cur) == 1 else f"{cur} {text}"


# ---------------------------------------------------------------------------
# Storage (one JSON file: accounts, registries and login sessions)
# ---------------------------------------------------------------------------

def _empty():
    return {"users": [], "registries": [], "sessions": {}}


def load_data():
    if USE_DB:
        # Deliberately not wrapped in try/except: if the database is unreachable or the stored
        # data is damaged we must fail, never carry on with "empty" data and overwrite it.
        text = _db_read_data()
        d = json.loads(text) if text else {}
    else:
        try:
            with open(DATA_FILE, encoding="utf-8") as f:
                d = json.load(f)
        except (OSError, ValueError):
            d = {}
    if not isinstance(d, dict):
        d = {}
    if "registries" not in d:  # file made by the single-registry version: keep it as an unclaimed registry
        old, d = d, _empty()
        if old.get("items") or old.get("orders"):
            d["registries"].append({
                "id": "legacy", "slug": "", "owner": None, "names": "", "date": "", "listed": True,
                "title": old.get("title") or "Our wedding registry", "message": old.get("message", ""),
                "items": old.get("items", []), "orders": old.get("orders", []),
            })
    d.setdefault("users", [])
    d.setdefault("sessions", {})
    for r in d["registries"]:
        r.setdefault("title", "Our wedding registry")
        r.setdefault("message", "")
        r.setdefault("names", "")
        r.setdefault("date", "")
        r.setdefault("listed", True)
        r.setdefault("items", [])
        r.setdefault("orders", [])
        for item in r["items"]:
            if "amount" not in item:
                item["amount"], item["currency"] = parse_price(item.get("price"))
    return d


def save_data(d, purchases=()):
    if USE_DB:
        _db_write_data(json.dumps(d, ensure_ascii=False), purchases)
        return
    tmp = DATA_FILE.with_suffix(".tmp")
    with open(tmp, "w", encoding="utf-8") as f:
        json.dump(d, f, ensure_ascii=False, indent=2)
    try:
        os.chmod(tmp, 0o600)  # accounts live in this file: keep it private to you
    except OSError:
        pass
    os.replace(tmp, DATA_FILE)
    if purchases:
        try:
            _log_purchases_local(purchases)
        except sqlite3.Error as e:  # the order is saved; sync_purchase_log() adds it at next start
            print(f"Could not write to {PURCHASE_DB.name}: {e}")


def _reg(d, rid):
    return next((r for r in d["registries"] if r["id"] == rid), None)


def download_image(url, ref, item_id):
    if (url or "").lower().startswith("data:image/"):
        return save_image_data(url, item_id)
    if not is_safe_url(url):
        return None
    clean = _clean_url(url)
    accept = "image/avif,image/webp,image/apng,image/*,*/*;q=0.8"
    for ua, r in ((USER_AGENTS[0], ref), (USER_AGENTS[0], None), (USER_AGENTS[2], None)):
        try:
            body, ctype, _, _ = fetch(clean, ua, accept, r, MAX_IMAGE + 1)
        except Exception:
            continue
        if 0 < len(body) <= MAX_IMAGE:
            ext = _detect_image_ext(body)
            if not ext and _looks_like_image(body):
                ext = EXT_BY_TYPE.get(ctype.split(";")[0].strip().lower())
            if ext:
                name = item_id + ext
                image_store(name, body)
                return name
    # Shop's image server refused us or returned an oversized file: fetch through a public image proxy.
    q_url = urllib.parse.quote(clean, safe="")
    for host in ("wsrv.nl", "images.weserv.nl"):
        try:
            proxy = f"https://{host}/?url={q_url}&w=1000&output=jpg"
            body, ctype, _, _ = fetch(proxy, USER_AGENTS[0], accept, None, MAX_IMAGE + 1)
            if 0 < len(body) <= MAX_IMAGE:
                ext = _detect_image_ext(body) or (
                    ".jpg" if ctype.lower().startswith("image/") and _looks_like_image(body) else None
                )
                if ext:
                    name = item_id + ext
                    image_store(name, body)
                    return name
        except Exception as e:
            print(f"[image] proxy {host} failed for {url}: {type(e).__name__}: {e}")
    return None


def takealot_preview(link):
    """Takealot builds its pages with JavaScript, so ask the JSON feed its own site uses."""
    p = urllib.parse.urlparse(link)
    host = p.hostname or ""
    plid = re.search(r"PLID\d+", p.path, re.I)
    if not plid or not (host == "takealot.com" or host.endswith(".takealot.com")):
        return None
    api = f"https://api.takealot.com/rest/v-1-11-0/product-details/{plid.group(0).upper()}?platform=desktop"
    routes = [api]
    key = os.environ.get("SCRAPER_API_KEY")
    if key:  # only if Takealot refuses the server directly
        routes.append("https://api.scraperapi.com/?api_key=" + urllib.parse.quote(key)
                      + "&country_code=za&url=" + urllib.parse.quote(api, safe=""))
    for n, url in enumerate(routes):
        try:
            body, _, _, _ = fetch(url, USER_AGENTS[0], "application/json", timeout=8 if n == 0 else 15)
            d = json.loads(body.decode("utf-8", errors="replace"))
            box = d.get("buybox") or {}
            items = box.get("items") or []
            chosen = next((i for i in items if i.get("is_selected")), items[0] if items else {})
            prices = box.get("prices") or []
            amount = chosen.get("price") or (prices[0] if prices else None)
            title = d.get("title") or (d.get("core") or {}).get("title") or ""
            images = [u.replace("{size}", "pdpxl") for u in (d.get("gallery") or {}).get("images") or []]
            if title and (amount or images):
                return {"title": title, "site": "Takealot", "image": images[0] if images else None,
                        "alt_images": images[1:5], "price": format_price(amount, "ZAR") if amount else None}
            print(f"[takealot] unexpected reply, fields: {list(d)[:15]}")
        except Exception as e:
            print(f"[takealot] route {n + 1} failed: {type(e).__name__}: {e}")
    return None


def _from_browser(page_html, link):
    """Reads the page data the browser extension sent. Returns (preview_or_None, note_for_errors)."""
    shop = takealot_preview(link)
    if shop:
        return shop, ""
    if not page_html:
        return None, "browser data: none received (old extension, or extension not installed)"
    res, problem, was_blocked = _preview_from_html(page_html, link, allow_no_image=True)
    if res:
        return res, ""
    dbg = re.search(r'name="wr:debug" content="([^"]*)"', page_html)
    return None, "browser data: " + ("shop showed a robot check" if was_blocked else (problem or "unreadable")) \
        + (" [" + dbg.group(1) + "]" if dbg else "")


def add_item(rid, link, page_html=None, image_data=None, qty=1):
    link = link.strip()
    if not link.lower().startswith(("http://", "https://")):
        link = "https://" + link
    with LOCK:
        r = _reg(load_data(), rid)
        if r is None:
            return {"error": "Registry not found."}
        if any(i["url"] == link for i in r["items"]):
            return {"error": "That item is already on the registry."}
    preview, note = _from_browser(page_html, link)
    if not preview:
        preview = get_preview(link, note)
    elif not image_data and not preview.get("image"):
        # Browser HTML lacked a picture (e.g. partial SSR shell): try server fallbacks before saving without one.
        srv = get_preview(link, note)
        if "error" not in srv:
            preview["image"] = srv.get("image")
            preview["alt_images"] = srv.get("alt_images") or []
            if not preview.get("price") and srv.get("price"):
                preview["price"] = srv["price"]
            if not preview.get("title") and srv.get("title"):
                preview["title"] = srv["title"]
    if "error" in preview:
        return preview
    item_id = uuid.uuid4().hex[:10]
    price = preview.get("price") or ""
    amount, currency = parse_price(price)

    saved_image = save_image_data(image_data, item_id) if image_data else None
    if not saved_image:
        candidates = []
        if preview.get("image"):
            candidates.append(preview["image"])
        candidates.extend(preview.get("alt_images") or [])
        for img_url in candidates:
            saved_image = download_image(img_url, link, item_id)
            if saved_image:
                break

    item = {
        "id": item_id,
        "url": link,
        "title": preview["title"] or preview["site"] or link,
        "site": preview["site"] or "",
        "price": price,
        "amount": amount,
        "currency": currency,
        "image": saved_image,
        "bought": False,
        "qty": clean_qty(qty),
        "got": 0,
    }
    with LOCK:
        d = load_data()
        r = _reg(d, rid)
        if r is None:
            return {"error": "Registry not found."}
        r["items"].append(item)
        save_data(d)
    return {"ok": True}


def preview_only(rid, link, page_html=None):
    """Looks up a product for the browser extension's popup without saving anything."""
    link = link.strip()
    if not link.lower().startswith(("http://", "https://")):
        link = "https://" + link
    with LOCK:
        r = _reg(load_data(), rid)
        exists = bool(r) and any(i["url"] == link for i in r["items"])
    p, note = _from_browser(page_html, link)
    if p:
        if not p.get("image"):
            srv = get_preview(link, note)
            if "error" not in srv:
                p["image"] = srv.get("image")
                if not p.get("price") and srv.get("price"):
                    p["price"] = srv["price"]
                if not p.get("title") and srv.get("title"):
                    p["title"] = srv["title"]
        # Picture is downloaded by the browser, not by this server.
        return {"title": p["title"], "site": p["site"], "price": p.get("price") or "",
                "image": None, "image_url": p["image"], "exists": exists}
    p = get_preview(link, note)
    if "error" in p:
        return p
    image = None
    if is_safe_url(p["image"]):
        clean = _clean_url(p["image"])
        for ua in USER_AGENTS[:2]:
            try:
                body, ctype, _, _ = fetch(clean, ua, "image/*,*/*;q=0.8", link, 2_000_001)
            except Exception:
                continue
            ext = _detect_image_ext(body)
            mime = TYPE_BY_EXT.get(ext) if ext else ctype.split(";")[0].strip().lower()
            if mime in EXT_BY_TYPE and 0 < len(body) <= 2_000_000 and _looks_like_image(body):
                image = f"data:{mime};base64," + base64.b64encode(body).decode()
                break
    return {"title": p["title"], "site": p["site"], "price": p.get("price") or "",
            "image": image, "image_url": p["image"], "exists": exists}


def update_item(rid, item_id, fields):
    with LOCK:
        d = load_data()
        r = _reg(d, rid)
        for item in (r["items"] if r else []):
            if item["id"] == item_id:
                if "qty" in fields:
                    done = got(item)  # read before qty changes
                    item["qty"] = max(clean_qty(fields["qty"]), done)
                    item["got"], item["bought"] = done, done >= item["qty"]
                if "got" in fields or "bought" in fields:
                    if "got" in fields:
                        count = clean_qty(fields["got"]) if fields["got"] else 0
                    else:
                        count = need(item) if fields["bought"] else 0
                    set_got(item, count)
                    item.pop("hold", None)
                    item.pop("holds", None)
                if "title" in fields and str(fields["title"]).strip():
                    item["title"] = str(fields["title"]).strip()[:300]
                if "price" in fields:
                    item["price"] = str(fields["price"]).strip()[:40]
                    item["amount"], item["currency"] = parse_price(item["price"])
                    if "price_issue" in item:
                        item.pop("price_issue")
                        item["price_ok"] = time.time()
                save_data(d)
                return {"ok": True}
    return {"error": "Item not found."}


def remove_item(rid, item_id):
    with LOCK:
        d = load_data()
        r = _reg(d, rid)
        if r is None:
            return {"error": "Registry not found."}
        for i in r["items"]:
            if i["id"] == item_id and i.get("image"):
                image_delete(Path(i["image"]).name)
        r["items"] = [i for i in r["items"] if i["id"] != item_id]
        save_data(d)
    return {"ok": True}


ADDRESS_FIELDS = (("name", "Recipient name", True), ("phone", "Phone number", True),
                  ("street", "Street address", True), ("unit", "Complex / unit", False),
                  ("suburb", "Suburb", True), ("city", "City", True),
                  ("province", "Province", True), ("code", "Postal code", True))


def clean_delivery(raw):
    raw = raw if isinstance(raw, dict) else {}
    if raw.get("mode") == "evermore":
        if not EVERMORE_ADDRESS.strip():
            return None, f"{BRAND} delivery is not available yet. Please enter your own address."
        return {"mode": "evermore"}, None
    out = {"mode": "own"}
    for key, label, needed in ADDRESS_FIELDS:
        out[key] = " ".join(str(raw.get(key, "")).split())[:120]
        if needed and not out[key]:
            return None, f"Delivery address: please fill in {label.lower()}."
    if not re.fullmatch(r"\d{4}", out["code"]):
        return None, "Delivery address: the postal code must be 4 digits."
    return out, None


def delivery_lines(r):
    """[label, value] pairs to paste into a shop's checkout, or [] if not set up."""
    d = r.get("delivery") or {}
    if d.get("mode") == "evermore":
        if not EVERMORE_ADDRESS.strip():
            return []
        out = [["Recipient name", f'{r["names"]} c/o {BRAND} ({r["slug"]})']]
        if EVERMORE_PHONE:
            out.append(["Phone number", EVERMORE_PHONE])
        return out + [["Address line", x.strip()] for x in EVERMORE_ADDRESS.splitlines() if x.strip()]
    return [[label, d[key]] for key, label, _ in ADDRESS_FIELDS if d.get(key)]


def is_direct(item):
    host = (urllib.parse.urlparse(item.get("url", "")).hostname or "").lower()
    return any(host == s or host.endswith("." + s) for s in DIRECT_SHOPS)


# QUANTITIES: "qty" is how many the couple need, "got" how many have been bought.
# "bought" stays true only once all of them are. Older gifts have neither and count as one.
MAX_QTY = 99


def clean_qty(value):
    try:
        return min(MAX_QTY, max(1, int(value)))
    except (TypeError, ValueError, OverflowError):
        return 1


def need(item):
    return clean_qty(item.get("qty", 1))


def got(item):
    return min(need(item), int(item.get("got", need(item) if item.get("bought") else 0)))


def left(item):
    return need(item) - got(item)


def set_got(item, count, name=""):
    """Change how many are bought, keeping one buyer name ("" = marked by the couple) per unit."""
    old = got(item)
    names = item.get("buyers") or [item.get("bought_by", "")] * old
    count = min(need(item), max(0, count))
    names = (names[:old] + [name] * count)[:count]
    item["buyers"], item["got"], item["bought"] = names, count, count >= need(item)
    shown = ", ".join(dict.fromkeys(n for n in names if n))
    if shown:
        item["bought_by"] = shown
    else:
        item.pop("bought_by", None)


def holds_on(item):
    """Guests who are buying one of these on the shop's site right now."""
    every = item.get("holds", []) + ([item["hold"]] if item.get("hold") else [])
    return [h for h in every if h.get("until", 0) > time.time()]


def held(item, token=""):
    """True when other guests have reserved everything that is still needed."""
    others = [h for h in holds_on(item) if h.get("token") != token]
    return left(item) > 0 and len(others) >= left(item)


def _public_reg(d, slug):
    return next((x for x in d["registries"] if x["slug"] == slug and x.get("owner")), None)


def guest_delivery(slug, ip):
    # Kept out of the main listing and rate limited, so addresses are harder to harvest.
    if rate_limited(ip + "|addr", limit=30):
        return {"error": "Too many requests. Please wait a minute."}
    with LOCK:
        r = _public_reg(load_data(), slug)
    lines = delivery_lines(r) if r else []
    return {"lines": lines} if lines else {"error": "The couple has not added a delivery address yet."}


def guest_gift(action, body, ip):
    """hold / release / bought, for gifts bought on the shop's own site."""
    if rate_limited(ip + "|gift", limit=30):
        return {"error": "Too many attempts. Please wait a minute and try again."}
    token = str(body.get("token", ""))[:64]
    with LOCK:
        d = load_data()
        r = _public_reg(d, str(body.get("slug", "")))
        item = next((i for i in r["items"] if i["id"] == str(body.get("id", ""))), None) if r else None
        if item is None or is_direct(item):
            return {"error": "That gift could not be found."}
        others = [h for h in holds_on(item) if not token or h.get("token") != token]
        if action == "release":
            item["holds"] = others
            item.pop("hold", None)
            save_data(d)
            return {"ok": True}
        if not left(item):
            return {"error": "This gift has already been marked as bought."}
        if held(item, token):
            return {"error": "Another guest is buying this gift right now. Please choose a different one."}
        if not delivery_lines(r):
            return {"error": "The couple has not added a delivery address yet."}
        if action == "hold":
            token = token or secrets.token_urlsafe(16)
            item["holds"] = others + [{"token": token, "until": time.time() + HOLD_HOURS * 3600}]
            item.pop("hold", None)
            save_data(d)
            return {"ok": True, "token": token}
        name = str(body.get("name", "")).strip()[:80]
        email = str(body.get("email", "")).strip()[:120]
        if not name:
            return {"error": "Please enter your name."}
        if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
            return {"error": "Please enter a valid email address."}
        if body.get("address_ok") is not True:
            return {"error": "Please confirm you used the delivery address shown."}
        cur = item.get("currency", "")
        count = clean_qty(body.get("qty", 1))
        spare = max(1, left(item) - len(others))
        if count > spare:
            return {"error": f"Only {spare} still needed. Please change the number."}
        cents = int(round((item.get("amount") or 0) * 100)) * count
        shop = item.get("site") or urllib.parse.urlparse(item["url"]).hostname or "the shop"
        order_no = str(body.get("order_no", "")).strip()[:60]
        r["orders"].append({
            "ref": "WR-" + uuid.uuid4().hex[:6].upper(),
            "time": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "guest": name, "email": email, "message": str(body.get("message", "")).strip()[:300],
            "items": [{"id": item["id"], "title": item["title"] + (f" \u00d7 {count}" if count > 1 else ""),
                       "price": item.get("price", ""), "qty": count}],
            "currency": cur, "total_cents": cents, "total": money(cents, cur),
            "payment": f"Paid at {shop}" + (f", order {order_no}" if order_no else ""),
            "status": "bought (confirmed by guest)",
        })
        set_got(item, got(item) + count, name)
        item["holds"] = others if left(item) else []
        item.pop("hold", None)
        ref = r["orders"][-1]["ref"]
        save_data(d, [row for row in purchase_rows(r) if row[0] == ref])
    return {"ok": True}


def partner_of(url):
    host = (urllib.parse.urlparse(url).hostname or "").lower()
    return next((n for n, h in VOUCHER_PARTNERS if host == h or host.endswith("." + h)), "")


def vouchers(orders):
    spent = {name: 0 for name, _ in VOUCHER_PARTNERS}
    for o in orders:
        if o.get("direct") and o.get("currency") == "R":
            for i in o["items"]:
                if "shop" in i:
                    spent[i["shop"]] = spent.get(i["shop"], 0) + i["cents"]
                else:  # orders placed before other shops were added were all Superbalist
                    spent["Superbalist"] += o["total_cents"] / len(o["items"])
    return [{"shop": n, "spent": c / 100,
             "earned": money(int(round(min(c / 100, VOUCHER_CAP) * VOUCHER_RATE * 100)), "R")}
            for n, c in spent.items()]


PRICE_RUN = threading.Lock()


def refresh_price(rid, item_id):
    """Re-reads one gift's price from the shop. True only if the saved price is now confirmed."""
    with LOCK:
        r = _reg(load_data(), rid)
    item = next((i for i in r["items"] if i["id"] == item_id), None) if r else None
    if item is None or item.get("bought"):
        return False
    url = item["url"]
    try:  # slow network work happens outside the lock
        found = takealot_preview(url) or get_preview(url)
        price = str(found.get("price") or "").strip()[:40]
        amount, currency = parse_price(price)
    except Exception as e:
        print(f"[price] {url}: {type(e).__name__}: {e}")
        amount, currency, price = None, "", ""
    with LOCK:
        d = load_data()
        r = _reg(d, rid)
        item = next((i for i in r["items"] if i["id"] == item_id), None) if r else None
        if item is None or item.get("bought"):
            return False
        item["price_checked"] = time.time()
        old, ok = item.get("amount"), False
        if not amount:
            item["price_issue"] = "We could not read the shop's price. Please check it yourself."
        elif old and (currency != item.get("currency") or abs(amount - old) > old * PRICE_JUMP):
            item["price_issue"] = f"The shop page now shows {price}. Please check it, then edit the price."
            item.pop("price_ok", None)  # a big change pauses on-site payment until the couple confirms
        else:
            item.update(price=price, amount=amount, currency=currency, price_ok=time.time())
            item.pop("price_issue", None)
            ok = True
        save_data(d)
    return ok


def refresh_all_prices():
    if not PRICE_RUN.acquire(blocking=False):
        return
    try:
        with LOCK:
            regs = load_data()["registries"]
        due = [(r["id"], i["id"]) for r in regs if r.get("owner") for i in r["items"]
               if not i.get("bought") and time.time() - i.get("price_checked", 0) > PRICE_HOURS * 3600]
        for rid, item_id in due:
            refresh_price(rid, item_id)
            time.sleep(3)  # be gentle with the shops
    finally:
        PRICE_RUN.release()


def price_loop():
    while True:
        try:
            refresh_all_prices()
        except Exception as e:
            print(f"[price] run failed: {type(e).__name__}: {e}")
        time.sleep(3600)


def verify_prices(body, ip):
    """Just before payment. Returns an error to show the guest, or None to carry on."""
    if rate_limited(ip + "|price"):
        return {"error": "Too many attempts. Please wait a minute and try again."}
    ids = body.get("ids") if isinstance(body.get("ids"), list) else []
    ids = list(dict.fromkeys(str(i) for i in ids))[:20]
    with LOCK:
        r = _public_reg(load_data(), str(body.get("slug", "")))
    if r is None:
        return None  # checkout() reports this
    for item in [i for i in r["items"] if i["id"] in ids and is_direct(i) and not i.get("bought")]:
        ok = refresh_price(r["id"], item["id"])
        with LOCK:  # read again: the check above may have changed the item
            item = next((i for i in _reg(load_data(), r["id"])["items"] if i["id"] == item["id"]), item)
        if not ok and time.time() - item.get("price_ok", 0) > PRICE_HOURS * 3600:
            return {"code": "price", "error": f'We can\u2019t confirm the current price of \u201c{item["title"]}\u201d, so it can\u2019t be paid for right now. Please remove it or try later.'}
    with LOCK:
        r = _public_reg(load_data(), str(body.get("slug", "")))
    qtys = body.get("qty") if isinstance(body.get("qty"), dict) else {}
    total = sum(int(round((i.get("amount") or 0) * 100)) * clean_qty(qtys.get(i["id"], 1))
                for i in r["items"] if i["id"] in ids)
    if total != body.get("expect_cents"):
        return {"code": "price", "error": "A price has changed at the shop. Please check your new total before paying."}
    return None


def valid_date(text):
    try:
        datetime.date.fromisoformat(text)
        return bool(re.fullmatch(r"\d{4}-\d{2}-\d{2}", text))
    except ValueError:
        return False


def update_settings(rid, fields):
    with LOCK:
        d = load_data()
        r = _reg(d, rid)
        if r is None:
            return {"error": "Registry not found."}
        if "title" in fields:
            r["title"] = str(fields["title"]).strip()[:120] or "Our wedding registry"
        if "message" in fields:
            r["message"] = str(fields["message"]).strip()[:400]
        if "date" in fields:
            text = str(fields["date"]).strip()
            r["date"] = text if (text == "" or valid_date(text)) else r["date"]
        if "delivery" in fields:
            delivery, err = clean_delivery(fields["delivery"])
            if err:
                return {"error": err}
            r["delivery"] = delivery
        if "listed" in fields:
            r["listed"] = bool(fields["listed"])
        if fields.get("tour_done"):
            r.pop("tour", None)
        save_data(d)
    return {"ok": True}


# ---------------------------------------------------------------------------
# Accounts and sessions
# ---------------------------------------------------------------------------
PW_ITER = 310_000
SESSION_DAYS = 30


def hash_pw(pw):
    salt = secrets.token_bytes(16)
    h = hashlib.pbkdf2_hmac("sha256", pw.encode(), salt, PW_ITER)
    return f"pbkdf2${PW_ITER}${salt.hex()}${h.hex()}"


def check_pw(pw, stored):
    try:
        _, it, salt, h = stored.split("$")
        calc = hashlib.pbkdf2_hmac("sha256", pw.encode(), bytes.fromhex(salt), int(it))
        return hmac.compare_digest(calc.hex(), h)
    except Exception:
        return False


DUMMY_HASH = hash_pw("not-a-real-password")  # makes unknown-email logins take as long as real ones


def _sid_key(sid):
    return hashlib.sha256(sid.encode()).hexdigest()


def _new_session(d, uid):
    now = time.time()
    d["sessions"] = {k: v for k, v in d["sessions"].items() if v["exp"] > now}
    sid = secrets.token_urlsafe(32)
    d["sessions"][_sid_key(sid)] = {"uid": uid, "exp": now + SESSION_DAYS * 86400}
    return sid


def _ctx(d, uid):
    u = next((x for x in d["users"] if x["id"] == uid), None)
    r = next((x for x in d["registries"] if x.get("owner") == uid), None)
    if not u or not r:
        return None
    return {"uid": uid, "email": u["email"], "rid": r["id"], "slug": r["slug"]}


def user_by_session(sid):
    with LOCK:
        d = load_data()
        s = d["sessions"].get(_sid_key(sid))
        if not s or s["exp"] < time.time():
            return None
        return _ctx(d, s["uid"])


def user_by_token(token):
    with LOCK:
        d = load_data()
        for u in d["users"]:
            if u.get("token") and hmac.compare_digest(u["token"], token):
                return _ctx(d, u["id"])
    return None


def user_token(uid):
    with LOCK:
        u = next((x for x in load_data()["users"] if x["id"] == uid), None)
        return u.get("token", "") if u else ""


def make_slug(d, names):
    base = re.sub(r"[^a-z0-9]+", "-", names.lower()).strip("-")[:40] or "registry"
    slug = base
    taken = {r["slug"] for r in d["registries"]}
    while slug in taken:
        slug = f"{base}-{secrets.token_hex(2)}"
    return slug


def signup(body, ip):
    if rate_limited(ip + "|auth", limit=10):
        return {"error": "Too many attempts. Please wait a minute and try again."}
    names = str(body.get("names", "")).strip()[:80]
    email = str(body.get("email", "")).strip().lower()[:120]
    pw = str(body.get("password", ""))
    date = str(body.get("date", "")).strip()
    if not names:
        return {"error": "Please enter your names, for example Thandi & Sipho."}
    if not re.fullmatch(r"[^@\s]+@[^@\s]+\.[^@\s]+", email):
        return {"error": "Please enter a valid email address."}
    if len(pw) < 8:
        return {"error": "Your password needs at least 8 characters."}
    if len(pw) > 200:
        return {"error": "That password is too long."}
    if date and not valid_date(date):
        return {"error": "Please choose a valid wedding date, or leave it empty."}
    delivery, err = clean_delivery(body.get("delivery"))
    if err:
        return {"error": err}
    with LOCK:
        d = load_data()
        if any(u["email"] == email for u in d["users"]):
            return {"error": "An account with that email already exists. Try logging in."}
        uid = uuid.uuid4().hex
        d["users"].append({
            "id": uid, "email": email, "pw": hash_pw(pw), "token": secrets.token_urlsafe(32),
            "created": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
        })
        legacy = next((r for r in d["registries"] if r.get("owner") is None), None)
        slug = make_slug(d, names)
        if legacy:  # the first account adopts a registry from the single-registry version
            legacy.update(owner=uid, slug=slug, names=names, date=date, delivery=delivery, tour=True)
        else:
            d["registries"].append({
                "id": uuid.uuid4().hex, "slug": slug, "owner": uid, "names": names, "date": date,
                "listed": True, "title": f"{names}\u2019s registry", "message": "",
                "items": [], "orders": [], "delivery": delivery, "tour": True,
            })
        sid = _new_session(d, uid)
        save_data(d)
    return {"ok": True, "_sid": sid}


def login(body, ip):
    if rate_limited(ip + "|auth", limit=10):
        return {"error": "Too many attempts. Please wait a minute and try again."}
    email = str(body.get("email", "")).strip().lower()[:120]
    pw = str(body.get("password", ""))[:200]
    with LOCK:
        d = load_data()
        user = next((u for u in d["users"] if u["email"] == email), None)
        ok = check_pw(pw, user["pw"] if user else DUMMY_HASH)
        if not (user and ok and _ctx(d, user["id"])):
            return {"error": "That email and password do not match."}
        sid = _new_session(d, user["id"])
        save_data(d)
    return {"ok": True, "_sid": sid}


def logout(sid):
    with LOCK:
        d = load_data()
        if d["sessions"].pop(_sid_key(sid), None) is not None:
            save_data(d)


def reset_password(email):
    """Command line only:  python wedding_registry.py --reset-password you@example.com"""
    email = email.strip().lower()
    with LOCK:
        d = load_data()
        user = next((u for u in d["users"] if u["email"] == email), None)
        if not user:
            return None
        temp = secrets.token_urlsafe(9)
        user["pw"] = hash_pw(temp)
        for k in [k for k, v in d["sessions"].items() if v["uid"] == user["id"]]:
            del d["sessions"][k]
        save_data(d)
    return temp


# ---------------------------------------------------------------------------
# Views and checkout
# ---------------------------------------------------------------------------

def lan_ip():
    try:
        s = socket.socket(socket.AF_INET, socket.SOCK_DGRAM)
        s.connect(("10.255.255.255", 1))  # no traffic is sent
        ip = s.getsockname()[0]
        s.close()
        return ip
    except OSError:
        return HOST


def public_base():
    return PUBLIC_URL or f"http://{lan_ip() if SHARE else HOST}:{PORT}"


def admin_view(ctx):
    with LOCK:
        d = load_data()
    r = _reg(d, ctx["rid"])
    totals = {}
    for o in r["orders"]:
        totals[o["currency"]] = totals.get(o["currency"], 0) + o["total_cents"]
    return {
        "title": r["title"], "message": r["message"], "date": r["date"], "listed": r["listed"],
        "items": [dict(i, direct=is_direct(i), held=bool(holds_on(i)), qty=need(i), got=got(i),
                       hold=None, holds=None) for i in r["items"]],
        "orders": r["orders"], "email": ctx["email"], "delivery": r.get("delivery"),
        "vouchers": vouchers(r["orders"]), "tour": bool(r.get("tour")),
        "raised": " + ".join(money(c, cur) for cur, c in totals.items()) or "0",
        "guest_url": f"{public_base()}/r/{r['slug']}",
    }


def guest_view(slug):
    with LOCK:
        d = load_data()
    r = next((x for x in d["registries"] if x["slug"] == slug and x.get("owner")), None)
    if r is None:
        return None
    items = []
    spent = {v["shop"]: v["spent"] for v in vouchers(r["orders"])}
    for i in r["items"]:
        items.append({
            "id": i["id"], "title": i["title"], "site": i.get("site", ""), "url": i["url"],
            "price": i.get("price", ""), "amount": i.get("amount"), "currency": i.get("currency", ""),
            "price_ok": i.get("price_ok"), "has_image": bool(i.get("image")), "bought": bool(i.get("bought")),
            "direct": is_direct(i), "held": held(i), "qty": need(i), "got": got(i), "left": left(i),
            "voucher": (is_direct(i) and i.get("currency") == "R"
                        and spent.get(partner_of(i["url"]), 0) < VOUCHER_CAP),
            "available": not i.get("bought") and not held(i) and (not is_direct(i) or i.get("amount") is not None),
        })
    return {"title": r["title"], "message": r["message"], "date": r["date"], "items": items}


def find_registries(q, ip):
    if rate_limited(ip + "|find", limit=40):
        return {"error": "Too many searches. Please wait a minute."}
    words = [w for w in re.split(r"\s+", q.lower().strip()) if w]
    if not words or sum(len(w) for w in words) < 2:
        return {"results": []}
    with LOCK:
        d = load_data()
    out = []
    for r in d["registries"]:
        if not r.get("owner") or not r.get("listed"):
            continue
        hay = f'{r["names"]} {r["title"]} {r["slug"]}'.lower()
        if all(w in hay for w in words):
            out.append({"slug": r["slug"], "names": r["names"] or r["title"], "date": r["date"],
                        "count": len(r["items"])})
    return {"results": out[:12]}


def rate_limited(key, limit=8, window=60):
    now = time.time()
    with RATE_LOCK:
        q = RATE.setdefault(key, collections.deque())
        while q and now - q[0] > window:
            q.popleft()
        if len(q) >= limit:
            return True
        q.append(now)
        return False


def checkout(body, ip):
    if rate_limited(ip + "|pay"):
        return {"error": "Too many attempts. Please wait a minute and try again."}
    name = str(body.get("name", "")).strip()[:80]
    email = str(body.get("email", "")).strip()[:120]
    message = str(body.get("message", "")).strip()[:300]
    ids = body.get("ids")
    card = body.get("card") if isinstance(body.get("card"), dict) else {}
    if not name:
        return {"error": "Please enter your name."}
    if "@" not in email or "." not in email.split("@")[-1] or " " in email:
        return {"error": "Please enter a valid email address."}
    if not isinstance(ids, list) or not ids:
        return {"error": "Your cart is empty."}
    ids = list(dict.fromkeys(str(i) for i in ids))

    with LOCK:
        d = load_data()
        r = next((x for x in d["registries"] if x["slug"] == str(body.get("slug", "")) and x.get("owner")), None)
        if r is None:
            return {"error": "This registry could not be found."}
        by_id = {i["id"]: i for i in r["items"]}
        chosen = [by_id.get(i) for i in ids]
        if any(c is None or c.get("bought") or c.get("amount") is None for c in chosen):
            return {"error": "Sorry, one of these gifts is no longer available.", "code": "unavailable"}
        qtys = body.get("qty") if isinstance(body.get("qty"), dict) else {}
        counts = {c["id"]: clean_qty(qtys.get(c["id"], 1)) for c in chosen}
        if any(counts[c["id"]] > left(c) for c in chosen):
            return {"error": "Sorry, not that many are still needed.", "code": "unavailable"}
        currencies = {c.get("currency", "") for c in chosen}
        if len(currencies) > 1:
            return {"error": "Please pay for items in different currencies separately."}
        if not all(is_direct(c) for c in chosen):
            return {"error": "One of these gifts must be bought on the shop's own site.", "code": "unavailable"}
        if not delivery_lines(r):
            return {"error": "The couple has not added a delivery address yet."}
        currency = currencies.pop()
        cents = sum(int(round(c["amount"] * 100)) * counts[c["id"]] for c in chosen)

        payment = process_payment(card.get("number", ""), card.get("expiry", ""),
                                  card.get("cvc", ""), cents, currency)
        if "error" in payment:
            return payment

        order = {
            "ref": "WR-" + uuid.uuid4().hex[:6].upper(),
            "time": datetime.datetime.now(datetime.timezone.utc).isoformat(timespec="seconds"),
            "guest": name, "email": email, "message": message,
            "items": [{"id": c["id"], "title": c["title"] + (f' \u00d7 {counts[c["id"]]}' if counts[c["id"]] > 1 else ""),
                       "price": c.get("price", ""), "qty": counts[c["id"]], "shop": partner_of(c["url"]),
                       "cents": int(round(c["amount"] * 100)) * counts[c["id"]]} for c in chosen],
            "currency": currency, "total_cents": cents, "total": money(cents, currency),
            "payment": f'{payment["brand"]} ending {payment["last4"]}',
            "status": "paid (test)", "direct": True,
            "deliver_to": ", ".join(v for _, v in delivery_lines(r)),
        }
        for c in chosen:
            set_got(c, got(c) + counts[c["id"]], name)
        r["orders"].append(order)
        save_data(d, [row for row in purchase_rows(r) if row[0] == order["ref"]])
    return {"ok": True, "order": {k: order[k] for k in ("ref", "total", "items", "payment")}}


def orders_csv(rid):
    def safe(v):
        v = str(v)
        return "'" + v if v[:1] in ("=", "+", "-", "@") else v
    with LOCK:
        r = _reg(load_data(), rid)
        orders = r["orders"] if r else []
    out = io.StringIO()
    w = csv.writer(out)
    w.writerow(["Reference", "Time (UTC)", "Guest", "Email", "Message", "Items", "Total", "Payment", "Status", "Deliver to"])
    for o in orders:
        w.writerow([safe(x) for x in (
            o["ref"], o["time"], o["guest"], o["email"], o["message"],
            "; ".join(i["title"] for i in o["items"]), o["total"], o["payment"], o["status"], o.get("deliver_to", ""))])
    return out.getvalue()


# ---------------------------------------------------------------------------
# Pages
# ---------------------------------------------------------------------------

BOOKMARKLET_TEMPLATE = r"""javascript:(function(){var o=[],s={};document.querySelectorAll('a[href]').forEach(function(a){var u;try{u=new URL(a.href,location.href)}catch(e){return}var p=u.pathname;if(u.protocol.indexOf('http')!==0)return;var pl=/PLID/.test(p);if(!(pl||p.indexOf('/dp/')>-1||p.indexOf('/product')>-1||p.indexOf('/p/')>-1||p.indexOf('/item')>-1))return;u.hash='';if(pl)u.search='';var k=u.href;if(!s[k]){s[k]=1;o.push(k)}});if(!o.length){alert('No product links found on this page. Scroll down so the products load, then try again.');return}window.open('__ORIGIN__/admin'+String.fromCharCode(35)+'add='+encodeURIComponent(o.join(' ')),'_blank')})()"""
BOOKMARKLET = BOOKMARKLET_TEMPLATE.replace("__ORIGIN__", BASE_URL)

BASE_CSS = r'''
:root{--bg:#f5f4f7;--surface:#fff;--text:#25222b;--muted:#6d6877;--line:#e0dce6;--accent:#7b3f6e;--accent-text:#fff;--error:#a63a2b;--ok:#2f7d58}
@media (prefers-color-scheme:dark){:root{--bg:#19161c;--surface:#231f28;--text:#f1eef5;--muted:#a39dae;--line:#3a3442;--accent:#d59ac6;--accent-text:#1d1220;--error:#f08b7a;--ok:#6fcf9f}}
*{box-sizing:border-box}
body{margin:0;background:var(--bg);color:var(--text);font-family:system-ui,-apple-system,"Segoe UI",Roboto,sans-serif;line-height:1.45}
input,textarea,button,select{font:inherit;color:inherit}
button{cursor:pointer}
:focus-visible{outline:2px solid var(--accent);outline-offset:2px}
.primary{padding:12px 18px;border:0;border-radius:10px;background:var(--accent);color:var(--accent-text);font-weight:600}
.primary:disabled{opacity:.55;cursor:not-allowed}
.ghost{padding:8px 12px;border:1px solid var(--line);border-radius:10px;background:transparent}
.ghost:hover{border-color:var(--accent)}
.field{width:100%;padding:11px 13px;border:1px solid var(--line);border-radius:10px;background:var(--surface)}
.error{color:var(--error)}
.card{background:var(--surface);border:1px solid var(--line);border-radius:14px;overflow:hidden;display:flex;flex-direction:column}
.card.gifted .pic,.card.gifted .body > :not(.actions){opacity:.5}
.pic{aspect-ratio:1/1;background:#fff;display:flex;align-items:center;justify-content:center;color:#888;font-size:.9rem}
.pic img{width:100%;height:100%;object-fit:contain}
.body{padding:12px 14px;display:flex;flex-direction:column;gap:4px;flex:1}
.name{font-weight:600;line-height:1.3;display:-webkit-box;-webkit-line-clamp:3;-webkit-box-orient:vertical;overflow:hidden}
.site{font-size:.8rem;color:var(--muted)}
.price{font-size:1.15rem;font-weight:700;color:var(--accent)}
.badge{font-size:.8rem;font-weight:600;color:var(--accent)}
.actions{display:flex;gap:6px;margin-top:auto;padding-top:10px;flex-wrap:wrap}
.actions button{padding:6px 10px;border:1px solid var(--line);border-radius:8px;background:transparent;font-size:.82rem}
.actions button:hover{border-color:var(--accent)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(210px,1fr));gap:16px}
dialog{border:0;border-radius:16px;padding:0;width:calc(100% - 24px);max-width:480px;background:var(--surface);color:var(--text);max-height:calc(100vh - 32px)}
dialog::backdrop{background:rgba(0,0,0,.5)}
.dlg{padding:22px}
.dlg h2{margin:0 0 14px;font-size:1.2rem}
label{display:block;font-size:.85rem;color:var(--muted);margin:12px 0 4px}
.row{display:flex;gap:10px}
.row > *{flex:1;min-width:0}
@media (prefers-reduced-motion:reduce){*{transition:none!important;animation:none!important}}
'''

ADMIN_PAGE = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="wedding-registry" content="admin">
<title>Registry admin</title>
<style>
/*BASE*/
#overlay{position:fixed;inset:0;z-index:50;background:rgba(123,63,110,.28);display:flex;align-items:center;justify-content:center;pointer-events:none}
#overlay[hidden]{display:none}
#overlay div{background:var(--surface);border:2px dashed var(--accent);border-radius:18px;padding:28px 36px;font-size:1.3rem;font-weight:700;color:var(--accent)}
.bulk-row{display:flex;gap:10px;align-items:center;padding:8px 0;border-bottom:1px solid var(--line);font-size:.9rem;margin:0;color:var(--text)}
.bulk-row .n{flex:1;min-width:0;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.bulk-row .st{font-size:.8rem;color:var(--muted);max-width:45%;text-align:right}
.bulk-row .st.err{color:var(--error)}
.bulk-row .st.ok{color:var(--ok)}
#bulk-list{max-height:260px;overflow:auto;margin:10px 0}
details summary{cursor:pointer;color:var(--accent);font-weight:600;font-size:.9rem}
.bm{display:inline-block;padding:8px 14px;border-radius:10px;background:var(--accent);color:var(--accent-text);text-decoration:none;font-weight:600;cursor:grab}
</style></head>
<body><main>
<div class="top">
<a class="brandlink" href="/"><i aria-hidden="true">◆</i> <b>__BRAND__ <span>Registry admin</span></b></a>
<div class="share"><span>Guest link</span><input id="glink" readonly aria-label="Guest link"><button class="ghost" id="copy" type="button">Copy</button></div>
<div class="acct"><span id="who"></span><button class="ghost" id="logout" type="button">Log out</button></div>
</div>
<header>
<input id="title" aria-label="Registry title" maxlength="120">
<textarea id="message" aria-label="Message to guests" rows="1" maxlength="400" placeholder="Add a short message for your guests"></textarea>
<div class="meta-row"><label class="datef">Wedding date <input type="date" id="wdate"></label><label class="tog"><input type="checkbox" id="listed"> Guests can find us by searching</label></div>
</header>
<div class="tabrow">
<div class="tabs" role="tablist">
<button class="tab" role="tab" id="tab-items" aria-selected="true">Gifts</button>
<button class="tab" role="tab" id="tab-orders" aria-selected="false">Orders</button>
</div>
<div class="stats"><span><b id="s-items">0</b> on registry</span><span><b id="s-gifted">0</b> gifted</span><span><b id="s-raised">0</b> bought</span></div>
</div>
<section id="panel-items">
<div class="addbox">
<h2>Add gifts</h2>
<p class="lede">There are two ways to add a gift. Use whichever suits you.</p>
<div class="way">
<h3>Add straight from a shop's website</h3>
<p>No copying or pasting. Works in Chrome or Edge on a computer.</p>
<ol class="steps">
<li><b>Install our browser extension (once)</b><button class="primary" type="button" id="ext-open">Get the browser extension</button></li>
<li><b>Visit ANY shop and open a product you love</b><span style="display:block;margin-bottom:8px">Items from the following shops get you a voucher when guests buy them through WishAnywhere:</span><div class="shops">__SHOPS__</div></li>
<li><b>Press “Add this item to registry” on the shop's page</b><span>The button appears at the bottom right, and the gift is on your list when you come back to this page. Then set how many you need.</span></li>
</ol>
</div>
<div class="way">
<h3>Or paste a product link</h3>
<p>Works on any device. Copy the product page's address and paste it here.</p>
<form id="add">
<input class="field" id="url" type="text" inputmode="url" autocomplete="off" placeholder="Paste a product link" aria-label="Product link" required>
<label class="howmany">How many?<input id="qty" type="number" min="1" max="99" value="1" inputmode="numeric"></label>
<button class="primary" id="go" type="submit">Add gift</button>
</form>
<div id="status" role="status"></div>
<div class="addmore"><button type="button" id="open-bulk">Add several at once</button><span class="drophint">You can also drag a product onto this page.</span></div>
</div>
</div>
<div class="grid" id="grid"></div>
<div class="empty" id="empty" hidden>No gifts yet. Add your first one using either option above.</div>
</section>
<section id="panel-orders" hidden>
<div style="text-align:right;margin-bottom:12px"><a class="ghost" id="csv" href="/orders.csv" download style="text-decoration:none;display:inline-block">Download orders (CSV)</a></div>
<div id="orders"></div>
<div class="empty" id="no-orders" hidden>No orders yet. Gifts that guests buy show up here.</div>
</section>
</main>
<dialog id="ext" style="max-width:560px"><div class="dlg">
<h2>Browser extension</h2>
<p id="ext-state" style="margin:0 0 12px;font-weight:600"></p>
<p style="font-size:.92rem;color:var(--muted)">On a product page, click the extension's icon (pin it from the puzzle-piece menu) and a small window shows the product and asks <b>Add to registry?</b> You also get an <b>Add to registry</b> button on every shop page, and a <b>+ Registry</b> button over products when you hover them.</p>
<ol style="line-height:1.75;padding-left:20px;font-size:.95rem">
<li><a href="/extension.zip" download>Download the extension</a> and unzip it. Keep the folder; do not delete it.</li>
<li>In Chrome open <b>chrome://extensions</b> (Edge: <b>edge://extensions</b>).</li>
<li>Turn on <b>Developer mode</b> (top right).</li>
<li>Press <b>Load unpacked</b> and choose the unzipped folder.</li>
<li>Refresh this page. This box then confirms it is working. (Updating an older copy? Press the reload arrow on the extension's card instead.)</li>
</ol>
<p style="font-size:.82rem;color:var(--muted)">It only sends a link to your registry when you click an Add button. This copy is linked to your account, so do not share it with anyone.</p>
<button class="primary" id="ext-close" type="button" style="width:100%">Close</button>
</div></dialog>
<div id="overlay" hidden><div>Drop to add to your registry</div></div>
<dialog id="bulk" style="max-width:640px"><div class="dlg">
<h2>Add many items</h2>
<label for="bulk-text">Paste product links, one per line. You can also paste a whole copied shop page (Ctrl+V) and the product links are picked out for you.</label>
<textarea class="field" id="bulk-text" rows="4" placeholder="https://superbalist.com/..."></textarea>
<div style="display:flex;justify-content:space-between;align-items:center;margin-top:10px;gap:8px;flex-wrap:wrap"><span id="bulk-count" style="color:var(--muted);font-size:.9rem"></span><span><button class="ghost" type="button" id="bulk-all">Select all</button> <button class="ghost" type="button" id="bulk-none">Select none</button></span></div>
<div id="bulk-list"></div>
<div id="bulk-msg" role="status" style="min-height:1.3em;font-size:.9rem;color:var(--muted)"></div>
<details style="margin:14px 0"><summary>Bookmark for any browser</summary>
<div style="font-size:.88rem;color:var(--muted)">
<p style="margin:8px 0">The browser extension already does this job. A bookmark is for browsers where you cannot install it.</p>
<div id="bm-auto-box" hidden style="margin:10px 0"><button class="primary" type="button" id="bm-auto">Add the bookmark for me</button> <span id="bm-state"></span></div>
<ol style="line-height:1.75;padding-left:20px;margin:10px 0">
<li>Press <button class="ghost" type="button" id="bm-copy" style="padding:3px 10px;font-size:.82rem">Copy bookmark code</button></li>
<li>On any page press <b id="bm-key">Ctrl + D</b>. Name it <b>Add to registry</b>, choose the Bookmarks bar, and save.</li>
<li>Right-click that bookmark, choose <b>Edit</b>, replace its address with the copied code, and save.</li>
<li>Or try dragging this to your bookmarks bar: <a class="bm" id="bm" href="#">Add to registry</a></li>
</ol>
<p style="margin:8px 0">To use it: open a shop category page, scroll so the products load, and click the bookmark.</p>
</div></details>
<div class="row"><button class="ghost" type="button" id="bulk-close">Close</button><button class="primary" type="button" id="bulk-go">Add items</button></div>
</div></dialog>
<dialog id="edit"><form class="dlg" id="edit-form" method="dialog">
<h2>Edit item</h2>
<label for="e-name">Name</label><input class="field" id="e-name" maxlength="300" required>
<label for="e-qty">How many do you need?</label><input class="field" id="e-qty" type="number" min="1" max="99" inputmode="numeric">
<label for="e-price">Price</label><input class="field" id="e-price" maxlength="40" placeholder="R1 299">
<div style="font-size:.8rem;color:var(--muted);margin-top:6px">Include the currency, for example R1 299 or $49.99. Guests can only buy items that have a price.</div>
<div class="row" style="margin-top:18px"><button class="ghost" type="button" id="e-cancel">Cancel</button><button class="primary" type="submit">Save</button></div>
</form></dialog>
<script>
const $=id=>document.getElementById(id);
const HDR={'X-Registry':'1','Content-Type':'application/json'};
let state={title:'',message:'',items:[],orders:[]};
let editing=null;

async function api(path,body){
  const r=await fetch(path,{method:'POST',headers:HDR,body:JSON.stringify(body||{})});
  return r.json();
}
function setStatus(m,e){$('status').textContent=m||'';$('status').className=e?'error':''}
function el(tag,cls,text){const n=document.createElement(tag);if(cls)n.className=cls;if(text!==undefined)n.textContent=text;return n}
async function load(){const r=await fetch('/api/admin');if(r.status===401){location.href='/login';return}state=await r.json();render()}

function render(){
  if(document.activeElement!==$('title'))$('title').value=state.title;
  if(document.activeElement!==$('message'))$('message').value=state.message;
  $('glink').value=state.guest_url;$('listed').checked=!!state.listed;$('who').textContent=state.email||'';if(document.activeElement!==$('wdate'))$('wdate').value=state.date||'';var pv=document.getElementById('preview');if(pv)pv.href=state.guest_url;
  const total=state.items.reduce((s,i)=>s+i.qty,0),gifted=state.items.reduce((s,i)=>s+i.got,0);
  $('s-items').textContent=total;$('s-gifted').textContent=gifted;$('s-raised').textContent=state.raised;
  $('empty').hidden=total>0;
  const grid=$('grid');grid.textContent='';
  for(const it of state.items){
    const card=el('article','card'+(it.bought?' gifted':''));
    const pic=el('div','pic');
    if(it.image){const img=el('img');img.alt='';img.loading='lazy';img.src='/img/'+it.id;pic.appendChild(img)}else pic.textContent='No picture';
    const body=el('div','body');
    const name=el('a','name',it.title);name.href=it.url;name.target='_blank';name.rel='noopener';name.style.color='inherit';
    body.appendChild(name);
    if(it.site)body.appendChild(el('div','site',it.site));
    if(it.price)body.appendChild(el('div','price',it.price+(it.qty>1?' each':'')));
    const step=el('div','qstep');
    const qb=(label,to,off,aria)=>{const x=el('button','',label);x.type='button';x.disabled=off;x.setAttribute('aria-label',aria+': '+it.title);x.onclick=async()=>{await api('/api/update',{id:it.id,qty:to});load()};return x};
    step.append(el('span','','Need'),qb('\u2212',it.qty-1,it.qty<=Math.max(1,it.got),'Need one fewer'),el('b','',it.qty),qb('+',it.qty+1,it.qty>=99,'Need one more'));
    if(it.qty>1)step.appendChild(el('small','',it.got+' gifted'));
    body.appendChild(step);
    if(it.price_ok&&!it.bought)body.appendChild(el('div','site','Price checked '+new Date(it.price_ok*1000).toLocaleDateString('en-ZA',{day:'numeric',month:'short'})));
    if(it.price_issue&&!it.bought){const w=el('div','pissue',it.price_issue);w.style.cssText='font-size:.8rem;color:var(--error)';body.appendChild(w)}
    if(it.held&&!it.bought)body.appendChild(el('div','site','A guest is buying this now'));
    if(it.direct&&it.amount==null&&!it.bought)body.appendChild(el('div','warn','Add a price so guests can buy this'));
    if(it.bought)body.appendChild(el('div','badge',it.bought_by?'Gifted by '+it.bought_by:'Gifted'));
    const actions=el('div','actions');
    const mark=(label,to)=>{const x=el('button','',label);x.onclick=async()=>{await api('/api/update',{id:it.id,got:to});load()};actions.appendChild(x)};
    if(!it.bought)mark(it.qty>1?'Mark 1 gifted':'Mark as gifted',it.got+1);
    if(it.got)mark(it.qty>1?'Undo 1':'Mark as available',it.got-1);
    const b2=el('button','','Edit');
    b2.onclick=()=>{editing=it;$('e-name').value=it.title;$('e-qty').value=it.qty;$('e-qty').min=Math.max(1,it.got);$('e-price').value=it.price||'';$('edit').showModal()};
    const b3=el('button','','Remove');
    b3.onclick=async()=>{if(!confirm('Remove "'+it.title+'" from the registry?'))return;await api('/api/remove',{id:it.id});load()};
    actions.append(b2,b3);body.appendChild(actions);card.append(pic,body);grid.appendChild(card);
  }
  const box=$('orders');box.textContent='';
  $('no-orders').hidden=state.orders.length>0;
  $('csv').hidden=state.orders.length===0;
  for(const o of [...state.orders].reverse()){
    const c=el('div','order');
    const head=el('div','head');
    head.append(el('span','',o.guest+' \u2014 '+o.total),el('span','',o.ref));
    c.appendChild(head);
    c.appendChild(el('div','meta',new Date(o.time).toLocaleString()+' \u00b7 '+o.email+' \u00b7 '+o.payment+' \u00b7 '+o.status+(o.deliver_to?' \u00b7 Deliver to: '+o.deliver_to:'')));
    const ul=el('ul');for(const i of o.items)ul.appendChild(el('li','',i.title+(i.price?' ('+i.price+')':'')));
    c.appendChild(ul);
    if(o.message)c.appendChild(el('div','msg',o.message));
    box.appendChild(c);
  }
}

function showTab(name){
  for(const t of ['items','orders']){
    $('tab-'+t).setAttribute('aria-selected',t===name);
    $('panel-'+t).hidden=t!==name;
  }
}
$('tab-items').onclick=()=>showTab('items');
$('tab-orders').onclick=()=>showTab('orders');

$('add').addEventListener('submit',async ev=>{
  ev.preventDefault();
  let link=$('url').value.trim();
  if(!/^https?:\/\//i.test(link))link='https://'+link;
  $('go').disabled=true;setStatus('Adding item\u2026');
  try{
    const d=await addItem(link,$('qty').value);
    if(d.error)throw new Error(d.error);
    $('url').value='';$('qty').value=1;setStatus('');await load();
  }catch(err){setStatus(err.message||'Something went wrong.',true)}
  finally{$('go').disabled=false}
});

$('edit-form').addEventListener('submit',async()=>{
  await api('/api/update',{id:editing.id,title:$('e-name').value,price:$('e-price').value,qty:$('e-qty').value});load();
});
$('e-cancel').onclick=()=>$('edit').close();

async function saveSettings(){await api('/api/settings',{title:$('title').value,message:$('message').value})}
$('title').addEventListener('change',saveSettings);
$('message').addEventListener('change',saveSettings);
$('copy').onclick=async()=>{
  try{await navigator.clipboard.writeText($('glink').value)}catch(e){$('glink').select();document.execCommand('copy')}
  $('copy').textContent='Copied';setTimeout(()=>$('copy').textContent='Copy',1500);
};

/* ---------- bulk add ---------- */
const sleep=ms=>new Promise(r=>setTimeout(r,ms));
const bulk={links:[],off:new Set(),rows:{},status:{},running:false,cancel:false};
const BM=__BM__;
$('bm').href=BM;
$('bm').onclick=e=>{e.preventDefault();$('bulk-msg').textContent='Drag this button to your bookmarks bar instead of clicking it.'};

function prettyName(u){
  try{
    const x=new URL(u);
    const host=x.hostname.replace(/^www\./,'');
    const seg=x.pathname.split('/').filter(Boolean).find(s=>!/^PLID\d+$/i.test(s)&&!/^\d+$/.test(s));
    if(!seg)return host;
    const t=decodeURIComponent(seg).replace(/[-_+]+/g,' ').trim();
    return t.charAt(0).toUpperCase()+t.slice(1)+' \u00b7 '+host;
  }catch(e){return u}
}
function parseLinks(text){
  const seen=new Set(),out=[];
  for(let w of text.split(/\s+/)){
    if(!w)continue;
    if(!/^https?:\/\//i.test(w)){if(!w.includes('.')||/[,;]/.test(w))continue;w='https://'+w}
    try{const u=new URL(w);if(!u.hostname.includes('.'))continue;w=u.href}catch(e){continue}
    if(!seen.has(w)){seen.add(w);out.push(w)}
  }
  return out;
}
function setRowStatus(u,kind,text){
  bulk.status[u]={kind,text};
  const s=bulk.rows[u];if(s){s.textContent=text;s.className='st '+kind}
}
function updateBulkCount(){
  const n=bulk.links.filter(u=>!bulk.off.has(u)).length;
  $('bulk-count').textContent=bulk.links.length?(n+' of '+bulk.links.length+' selected'):'';
  $('bulk-go').disabled=bulk.running||n===0||n>100;
  $('bulk-go').textContent=bulk.running?'Adding\u2026':(n?'Add '+n+(n===1?' item':' items'):'Add items');
  if(n>100)$('bulk-msg').textContent='Please add up to 100 items at a time.';
}
function renderBulk(){
  bulk.links=parseLinks($('bulk-text').value);
  const list=$('bulk-list');list.textContent='';bulk.rows={};
  for(const u of bulk.links){
    const row=el('label','bulk-row');
    const cb=document.createElement('input');cb.type='checkbox';cb.checked=!bulk.off.has(u);cb.disabled=bulk.running;
    cb.onchange=()=>{cb.checked?bulk.off.delete(u):bulk.off.add(u);updateBulkCount()};
    const n=el('span','n',prettyName(u));n.title=u;
    const st=el('span','st','');bulk.rows[u]=st;
    row.append(cb,n,st);list.appendChild(row);
    const prev=bulk.status[u];if(prev)setRowStatus(u,prev.kind,prev.text);
  }
  updateBulkCount();
}
function openBulk(text){
  $('bulk-text').value=text||'';bulk.off=new Set();bulk.status={};bulk.cancel=false;
  $('bulk-msg').textContent='';renderBulk();$('bulk').showModal();
}
async function runBulk(){
  const todo=bulk.links.filter(u=>!bulk.off.has(u));
  if(!todo.length)return;
  bulk.running=true;bulk.cancel=false;$('bulk-text').disabled=true;$('bulk-msg').textContent='';
  for(const cb of $('bulk-list').querySelectorAll('input'))cb.disabled=true;
  updateBulkCount();
  let added=0;const failed=[];
  for(let i=0;i<todo.length&&!bulk.cancel;i++){
    const u=todo[i];
    setRowStatus(u,'','Adding\u2026');
    $('bulk-msg').textContent='Adding '+(i+1)+' of '+todo.length+'\u2026';
    let d;try{d=await addItem(u)}catch(e){d={error:'Could not reach the app.'}}
    if(d.error){setRowStatus(u,'err',d.error);failed.push(u)}else{setRowStatus(u,'ok','Added \u2713');added++}
    await sleep(300);
  }
  bulk.running=false;$('bulk-text').disabled=false;
  await load();
  $('bulk-msg').textContent=(bulk.cancel?'Stopped. ':'')+'Added '+added+(added===1?' item':' items')+(failed.length?'. '+failed.length+' could not be added and are still listed so you can try again.':'.');
  bulk.off=new Set();
  $('bulk-text').value=failed.join('\n');
  renderBulk();
}
$('open-bulk').onclick=()=>openBulk('');
$('bulk-text').addEventListener('input',()=>{bulk.status={};renderBulk()});
$('bulk-all').onclick=()=>{bulk.off=new Set();for(const cb of $('bulk-list').querySelectorAll('input'))cb.checked=true;updateBulkCount()};
$('bulk-none').onclick=()=>{bulk.off=new Set(bulk.links);for(const cb of $('bulk-list').querySelectorAll('input'))cb.checked=false;updateBulkCount()};
$('bulk-go').onclick=runBulk;
$('bulk-close').onclick=()=>$('bulk').close();
$('bulk').addEventListener('close',()=>{bulk.cancel=true});

/* ---------- drag, drop and paste ---------- */
function normalizeLink(h){
  try{
    const u=new URL(h);
    if(!/^https?:$/.test(u.protocol))return null;
    if(/\.(jpe?g|png|gif|webp|avif|svg)$/i.test(u.pathname))return null;
    u.hash='';if(/PLID\d+/i.test(u.pathname))u.search='';
    return u.href;
  }catch(e){return null}
}
function isProductLink(h){
  try{const p=new URL(h).pathname;return /PLID\d+/i.test(p)||/\/(dp|product|products|p|item|items)\//i.test(p)}catch(e){return false}
}
function linksFrom(html,plain,uriList){
  const all=[];
  if(html){try{new DOMParser().parseFromString(html,'text/html').querySelectorAll('a[href]').forEach(a=>all.push(a.getAttribute('href')))}catch(e){}}
  for(const l of (uriList||'').split(/\r?\n/))if(l&&!l.startsWith('#'))all.push(l);
  for(const w of (plain||'').split(/\s+/))if(/^https?:\/\//i.test(w))all.push(w);
  const seen=new Set(),out=[];
  for(const h of all){const n=normalizeLink(h);if(n&&!seen.has(n)){seen.add(n);out.push(n)}}
  const prod=out.filter(isProductLink);
  return prod.length?prod:out;
}
function addToBulk(links){
  if($('bulk').open&&bulk.running)return;
  if($('bulk').open){
    const have=new Set(bulk.links);
    const extra=links.filter(l=>!have.has(l));
    $('bulk-text').value=($('bulk-text').value.trim()+'\n'+extra.join('\n')).trim();
    bulk.status={};renderBulk();
  }else openBulk(links.join('\n'));
  $('bulk-msg').textContent='Found '+links.length+(links.length===1?' link':' links')+'. Untick any you do not want, then press Add.';
}

const dropQ=[];let dropBusy=false;
async function pumpDrops(){
  if(dropBusy)return;
  dropBusy=true;let added=0;const errors=[];
  while(dropQ.length){
    const u=dropQ.shift();
    setStatus('Adding '+prettyName(u)+(dropQ.length?' ('+dropQ.length+' more waiting)':'')+'\u2026');
    let d;try{d=await addItem(u)}catch(e){d={error:'Could not reach the app.'}}
    if(d.error)errors.push(prettyName(u)+': '+d.error);else{added++;await load()}
  }
  dropBusy=false;
  setStatus((added?'Added '+added+(added===1?' item.':' items.'):'')+(errors.length?(added?' ':'')+errors.join(' '):''),errors.length>0);
}

let dragDepth=0;
const linkDrag=e=>{const t=e.dataTransfer&&e.dataTransfer.types;return !!t&&['text/uri-list','text/html','text/plain'].some(x=>Array.from(t).includes(x))};
const inField=e=>e.target&&(e.target.tagName==='INPUT'||e.target.tagName==='TEXTAREA');
window.addEventListener('dragenter',e=>{if(!linkDrag(e)||inField(e))return;dragDepth++;$('overlay').hidden=false});
window.addEventListener('dragleave',e=>{if(!linkDrag(e))return;dragDepth=Math.max(0,dragDepth-1);if(!dragDepth)$('overlay').hidden=true});
window.addEventListener('dragover',e=>{if(linkDrag(e)&&!inField(e))e.preventDefault()});
window.addEventListener('drop',e=>{
  dragDepth=0;$('overlay').hidden=true;
  if(!linkDrag(e)||inField(e))return;
  e.preventDefault();
  const dt=e.dataTransfer;
  const links=linksFrom(dt.getData('text/html'),dt.getData('text/plain'),dt.getData('text/uri-list'));
  if(!links.length){
    if(Array.from(dt.types).some(x=>x==='text/uri-list'||x==='text/html')){showTab('items');setStatus('No product link found in what you dropped. Try dragging the product picture or its title.',true)}
    return;
  }
  if($('bulk').open||links.length>1){addToBulk(links);return}
  showTab('items');dropQ.push(links[0]);pumpDrops();
});
document.addEventListener('paste',e=>{
  if(e.target&&(e.target.tagName==='INPUT'||e.target.tagName==='TEXTAREA')&&e.target.id!=='bulk-text')return;
  const cd=e.clipboardData;if(!cd)return;
  const links=linksFrom(cd.getData('text/html'),cd.getData('text/plain'),'');
  if(!links.length)return;
  e.preventDefault();addToBulk(links);
});
$('bm-copy').onclick=async()=>{
  try{await navigator.clipboard.writeText(BM);$('bm-copy').textContent='Copied'}catch(e){$('bm-copy').textContent='Copy failed'}
  setTimeout(()=>$('bm-copy').textContent='Copy bookmark code',1800);
};

/* ---------- shop bar and extension ---------- */
$('url').addEventListener('paste',e=>{
  const t=(e.clipboardData&&e.clipboardData.getData('text/plain')||'').trim();
  const l=/\s/.test(t)?parseLinks(t):[];
  if(l.length>1){e.preventDefault();openBulk(l.join('\n'))}
});
const extInstalled=()=>document.documentElement.dataset.wrExtension==='1';
function gatherViaExt(url){
  return new Promise(function(resolve){
    if(!extInstalled()){resolve(null);return}
    const id=Math.random().toString(36).slice(2);
    let t=null;
    const h=function(e){
      if(e.source!==window||!e.data||e.data.wrResponse!=='gather'||e.data.id!==id)return;
      const r=e.data.result||{};done(r.error||(!r.html&&!r.image_data)?null:r);
    };
    const done=function(v){window.removeEventListener('message',h);clearTimeout(t);resolve(v)};
    t=setTimeout(function(){done(null)},35000);
    window.addEventListener('message',h);
    window.postMessage({wrRequest:'gather',id:id,url:url},location.origin);
  });
}
async function addItem(url,qty){
  const g=await gatherViaExt(url);
  return api('/api/add',g?{url:url,qty:qty,html:g.html||undefined,image_data:g.image_data||undefined}:{url:url,qty:qty});
}
function refreshExt(){
  const ok=extInstalled();
  $('bm-auto-box').hidden=!ok;
  $('ext-open').textContent=ok?'Extension installed \u2713':'Get the browser extension';
  $('ext-state').textContent=ok?'The extension is installed and working on this computer.':'The extension is not detected yet.';
  $('ext-state').style.color=ok?'var(--ok)':'var(--muted)';
}
$('ext-open').onclick=()=>{refreshExt();$('ext').showModal()};
$('bm-key').textContent=/Mac|iPhone|iPad/i.test(navigator.platform||navigator.userAgent)?'\u2318 + D':'Ctrl + D';
$('bm-auto').onclick=()=>{
  $('bm-state').textContent='Adding\u2026';
  window.postMessage({wrRequest:'bookmark'},location.origin);
  setTimeout(()=>{if($('bm-state').textContent==='Adding\u2026')$('bm-state').textContent='No answer. Reload the extension on chrome://extensions and refresh this page.'},4000);
};
window.addEventListener('message',e=>{
  if(e.source!==window||!e.data||e.data.wrResponse!=='bookmark')return;
  const r=e.data.result||{};
  $('bm-state').textContent=r.error?'Could not add it: '+r.error+' Use the steps below instead.':(r.existed?'The bookmark is already in your bookmarks bar.':'Added to your bookmarks bar \u2713');
});
$('ext-close').onclick=()=>$('ext').close();
document.addEventListener('visibilitychange',()=>{if(!document.hidden&&!bulk.running)load()});
setTimeout(refreshExt,1200);setTimeout(refreshExt,3500);
if(location.hash.startsWith('#add=')){
  let t='';try{t=decodeURIComponent(location.hash.slice(5))}catch(e){}
  history.replaceState(null,'',location.pathname+location.search);
  if(t)openBulk(t);
}
load();
</script></body></html>
'''

GUEST_PAGE = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1, viewport-fit=cover">
<meta name="wedding-registry" content="guest">
<title>Wedding registry</title>
__FAV__
<style>
/*BASE*/
</style></head>
<body>
<header class="top"><div class="wrap">
<a class="mark" href="/"><i></i>__BRAND__</a>
<button class="cartbtn" id="cartbtn" type="button" aria-label="Open your cart">
<svg width="18" height="18" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round" stroke-linejoin="round" aria-hidden="true"><path d="M6 7h12l-1 13H7L6 7z"/><path d="M9 7a3 3 0 016 0"/></svg>
<span>Cart</span><b id="ccount" hidden>0</b></button>
</div></header>

<main class="wrap">
<section class="hero">
<div class="when" id="when"></div>
<h1 id="title">Wedding registry</h1>
<p id="message"></p>
<div class="prog" id="progress" hidden><div class="track"><i id="fill"></i></div><small id="ptext"></small></div>
</section>

<div class="toolbar" id="toolbar" hidden>
<div class="tl">
<div class="chips" id="chips" role="group" aria-label="Show gifts">
<button class="pill" type="button" data-f="open" aria-pressed="true">Available<small id="c-open"></small></button>
<button class="pill" type="button" data-f="all" aria-pressed="false">All<small id="c-all"></small></button>
<button class="pill" type="button" data-f="gone" aria-pressed="false">Chosen<small id="c-gone"></small></button>
</div>
<div class="search"><svg viewBox="0 0 24 24" stroke-linecap="round" aria-hidden="true"><circle cx="11" cy="11" r="7"/><path d="M21 21l-4.3-4.3"/></svg><input id="q" type="search" placeholder="Search gifts" aria-label="Search gifts" autocomplete="off"></div>
</div>
<div class="tr">
<select id="sort" aria-label="Sort gifts"><option value="default">Our picks</option><option value="low">Price: low to high</option><option value="high">Price: high to low</option></select>
<div class="views" role="group" aria-label="Layout">
<button type="button" data-v="grid" aria-label="Grid view" aria-pressed="true"><svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linejoin="round"><rect x="4" y="4" width="6.5" height="6.5" rx="1"/><rect x="13.5" y="4" width="6.5" height="6.5" rx="1"/><rect x="4" y="13.5" width="6.5" height="6.5" rx="1"/><rect x="13.5" y="13.5" width="6.5" height="6.5" rx="1"/></svg></button>
<button type="button" data-v="list" aria-label="List view" aria-pressed="false"><svg width="17" height="17" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2" stroke-linecap="round"><path d="M4 6h16M4 12h16M4 18h16"/></svg></button>
</div>
</div>
</div>

<div class="grid" id="grid" aria-live="polite"></div>
<div class="empty" id="empty" hidden></div>
</main>

<footer class="foot">A registry made with __BRAND__ &middot; <a href="/signup">Create yours</a></footer>

<button class="cartbar" id="cartbar" type="button" hidden></button>

<dialog id="cnote" aria-labelledby="cn-title"><div class="bx">
<h2 id="cn-title">A note from the couple</h2><p class="msg" id="cn-text"></p>
<button class="primary" type="button" onclick="this.closest('dialog').close()">View the registry</button>
</div></dialog>
<div id="pending" role="status" hidden></div>
<dialog id="buy" aria-labelledby="b-title"><div class="bx">
<button class="close" id="b-x" type="button" aria-label="Close">&times;</button>
<h2 id="b-title"></h2><p id="b-sub"></p>
<div id="b-flow">
<p class="stepno" id="b-stepno" aria-live="polite"></p><div class="bar" aria-hidden="true"><i id="b-bar"></i></div>
<section data-s="1"><h3>First, keep this delivery address</h3>
<p>The shop will ask where to send the gift. Use <b>this</b> address, not your own. You can also write it down.</p>
<div id="b-addr"></div><button class="ghost big" type="button" id="b-all">Copy the whole address</button>
<button class="primary big" type="button" id="b-next">Next</button></section>
<section data-s="2"><h3>Now buy the gift at the shop</h3>
<ol class="todo"><li>Press the big button below. The shop opens in a new page.</li><li>Put the gift in your basket.</li><li>When asked for a delivery address, use the one from step 1.</li><li>Pay the shop.</li></ol>
<div class="next3"><strong>Paying is not the last step</strong>
<p><b>Step 3:</b> come back to this page and press <b>“Yes, I bought it”</b>. This stops someone else buying the same gift.</p></div>
<a class="primary big" id="b-shop" target="_blank" rel="noopener"></a>
<button class="ghost big" type="button" data-go="1">Show the address again</button></section>
<section data-s="3"><h3>Did you finish buying the gift?</h3>
<p>Please tell us, so that nobody else buys the same one.</p>
<button class="primary big" type="button" data-go="4">Yes, I bought it</button>
<button class="ghost big" type="button" data-go="2">Not yet, take me back</button>
<button class="ghost big" type="button" id="b-release">No, I won’t be buying it</button></section>
<section data-s="4"><h3>Tell the couple it’s from you</h3>
<form id="b-form" novalidate>
<div id="b-qtybox"><label for="b-qty">How many did you buy?</label><input class="field" id="b-qty" type="number" min="1" value="1" inputmode="numeric"></div>
<label for="b-name">Your name</label><input class="field" id="b-name" maxlength="80" autocomplete="name">
<label for="b-email">Your email address</label><input class="field" id="b-email" type="email" maxlength="120" autocomplete="email">
<label for="b-msg">Message to the couple (you may leave this empty)</label><textarea class="field" id="b-msg" rows="2" maxlength="300"></textarea>
<label for="b-order">Shop order number (you may leave this empty)</label><input class="field" id="b-order" maxlength="60">
<label class="chk"><input type="checkbox" id="b-ok"> Tick here: I sent it to the address shown in step 1</label>
<button class="primary big" type="submit" id="b-done">Send to the couple</button>
<button class="ghost big" type="button" data-go="3">Go back</button>
</form></section>
<div class="error" id="b-err" role="alert"></div></div>
<button class="primary big" type="button" id="b-close" hidden>Close</button>
</div></dialog>

<dialog id="qv" aria-label="Gift details"><div class="qv">
<button class="close" id="qv-x" aria-label="Close">&times;</button>
<div class="qv-body" id="qv-body"></div>
</div></dialog>

<dialog id="dlg" aria-labelledby="dtitle"><div class="dlg">
<button class="close" id="x" aria-label="Close">&times;</button>
<ol class="steps2" id="steps" aria-label="Checkout progress"><li>Cart</li><li>Details</li><li>Payment</li></ol>

<div id="v-cart">
<h2 id="dtitle">Your gifts</h2>
<div id="lines"></div>
<div class="error" id="cnotice" role="alert"></div>
<div class="total"><span>Total</span><span id="ctotal"></span></div>
<div class="error" id="cwarn" hidden>These gifts are in different currencies. Please pay for them separately.</div>
<button class="primary wide" id="tocheckout" type="button">Continue to checkout</button>
</div>

<form id="v-pay" hidden autocomplete="off" novalidate>
<div id="p-details">
<h2>Your details</h2>
<p class="sub">So the couple knows who your gift is from. We send it to their delivery address, so you don’t need to enter it.</p>
<label for="g-name">Your name</label><input class="field" id="g-name" maxlength="80" autocomplete="name">
<label for="g-email">Email</label><input class="field" id="g-email" type="email" maxlength="120" autocomplete="email">
<label for="g-msg">Message to the couple <span class="opt">(optional)</span></label><textarea class="field" id="g-msg" rows="3" maxlength="300" placeholder="Wishing you a lifetime of happiness&hellip;"></textarea>
<div class="error" id="derr" role="alert"></div>
<div class="row act"><button class="ghost" type="button" id="back">Back</button><button class="primary" type="submit" id="pnext">Continue</button></div>
</div>
<div id="p-card" hidden>
<h2>Payment</h2>
<div class="notice"><b>Test mode.</b> No real payment is taken. Use <b>4242 4242 4242 4242</b>, any future expiry and any 3 digit code. To see a decline, use 4000 0000 0000 0002. <button class="ghost sm" type="button" id="fill-test">Fill test card</button></div>
<label for="c-num">Card number</label><input class="field" id="c-num" inputmode="numeric" maxlength="23" placeholder="1234 5678 9012 3456" autocomplete="off">
<div class="row"><div><label for="c-exp">Expiry</label><input class="field" id="c-exp" inputmode="numeric" maxlength="5" placeholder="MM/YY" autocomplete="off"></div>
<div><label for="c-cvc">Security code</label><input class="field" id="c-cvc" inputmode="numeric" maxlength="4" placeholder="123" autocomplete="off"></div></div>
<div class="error" id="perr" role="alert"></div>
<div class="row act"><button class="ghost" type="button" id="back2">Back</button><button class="primary" type="submit" id="pay"></button></div>
</div>
</form>

<div id="v-done" class="done" hidden>
<div class="tick" aria-hidden="true">&#10003;</div>
<h2>Thank you!</h2>
<p id="dmsg"></p>
<ul id="dlist"></ul>
<p class="ref" id="dref"></p>
<button class="primary wide" id="dclose" type="button">Back to the registry</button>
</div>
</div></dialog>

<script>
const $=id=>document.getElementById(id);
const TEST=['4242424242424242','5555555555554444','4000000000000002'];
const SLUG=decodeURIComponent(location.pathname.split('/')[2]||'');
let data={title:'',message:'',date:'',items:[]};
let cart=[];
try{cart=JSON.parse(localStorage.getItem('wr_cart_'+SLUG)||'[]')}catch(e){cart=[]}
const saveCart=()=>{try{localStorage.setItem('wr_cart_'+SLUG,JSON.stringify(cart))}catch(e){}};
let filter='open',query='',layout='grid',first=true,qvId=null,pane='details';
try{layout=localStorage.getItem('wr_layout')==='list'?'list':'grid'}catch(e){}
const say=m=>{if(window.toast)window.toast(m)};
const ICON={
  plus:'<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.2" stroke-linecap="round" stroke-linejoin="round"><path d="M12 5v14M5 12h14"/></svg>',
  check:'<svg width="20" height="20" viewBox="0 0 24 24" fill="none" stroke="currentColor" stroke-width="2.4" stroke-linecap="round" stroke-linejoin="round"><path d="M5 13l4 4L19 7"/></svg>'
};
function money(v,cur){
  const whole=Math.round(v*100)%100===0;
  let t=v.toLocaleString('en-US',whole?{maximumFractionDigits:0}:{minimumFractionDigits:2,maximumFractionDigits:2});
  if(cur==='R')t=t.replace(/,/g,' ');
  return !cur?t:(cur.length===1?cur+t:cur+' '+t);
}
function el(tag,cls,text){const n=document.createElement(tag);if(cls)n.className=cls;if(text!==undefined)n.textContent=text;return n}
function vbadge(){
  const b=el('span','vbadge');b.title='Voucher gift';
  b.innerHTML='<svg width="11" height="11" viewBox="0 0 24 24" fill="currentColor" aria-hidden="true"><path d="M3 6h18v4a2 2 0 000 4v4H3v-4a2 2 0 000-4z"/></svg>5%';
  return b;
}
const VNOTE='The couple receive a 5% voucher when this gift is bought here.';
const byId=id=>data.items.find(i=>i.id===id);
let qtys={};
try{qtys=JSON.parse(localStorage.getItem('wr_qty_'+SLUG)||'{}')}catch(e){}
const howMany=it=>Math.min(Math.max(1,qtys[it.id]||1),it.left||1);
function setQty(id,n){qtys[id]=n;try{localStorage.setItem('wr_qty_'+SLUG,JSON.stringify(qtys))}catch(e){}renderCart();renderBar()}
const needText=it=>it.got+' of '+it.qty+' bought';
function cartInfo(){
  const items=cart.map(byId).filter(Boolean);
  const curs=[...new Set(items.map(i=>i.currency))];
  const cents=items.reduce((s,i)=>s+Math.round(i.amount*100)*howMany(i),0);
  return {items,mixed:curs.length>1,cur:curs[0]||'',sum:cents/100};
}

/* loading placeholders */
for(let i=0;i<6;i++){const s=el('div','skel');s.innerHTML='<i></i><b></b><b style="width:40%"></b>';$('grid').appendChild(s)}

async function load(){
  let r;try{r=await fetch('/api/guest/registry?slug='+encodeURIComponent(SLUG))}catch(e){return}
  if(!r.ok){location.href='/';return}
  data=await r.json();
  cart=cart.filter(id=>{const i=byId(id);return i&&i.available&&i.direct});
  saveCart();
  if(first){first=false;const n=(data.message||'').trim();if(n){$('cn-text').textContent=n;$('cnote').showModal()}if(data.items.length&&!data.items.some(i=>!i.bought))filter='all'}
  render();paintPending();
}

function card(it){
  const inCart=cart.includes(it.id);
  const c=el('article','gift'+(it.bought?' gone':'')+(inCart?' incart':''));
  const media=el('div','media');
  const pic=el('button','pic');pic.type='button';pic.setAttribute('aria-label','View details: '+it.title);pic.onclick=()=>openQV(it.id);
  if(it.has_image){const img=el('img');img.alt='';img.loading='lazy';img.src='/img/'+it.id;pic.appendChild(img)}else pic.appendChild(el('span','noimg','No picture'));
  media.appendChild(pic);
  if(it.direct)media.appendChild(vbadge());
  if(it.bought)media.appendChild(el('span','tag','Chosen'));
  else if(it.held)media.appendChild(el('span','tag',holds[it.id]?'Waiting for you':'Being bought'));
  else if(it.available&&it.direct){
    const qa=el('button','qa');qa.type='button';qa.innerHTML=inCart?ICON.check:ICON.plus;
    qa.setAttribute('aria-label',(inCart?'Remove from cart: ':'Add to cart: ')+it.title);
    qa.onclick=()=>toggle(it.id);media.appendChild(qa);
  }
  const gb=el('div','gb');
  const nm=el('button','name',it.title);nm.type='button';nm.onclick=()=>openQV(it.id);
  gb.append(nm,el('div','price',it.amount!=null?it.price:'Price not set'));
  if(it.price_ok&&!it.bought)gb.appendChild(el('small','checked','Price checked '+new Date(it.price_ok*1000).toLocaleDateString('en-ZA',{day:'numeric',month:'short'})));
  if(it.qty>1&&!it.bought)gb.appendChild(el('small','checked',needText(it)+' \u00b7 '+it.left+' still needed'));
  if(it.voucher&&!it.bought)gb.appendChild(el('small','vnote',VNOTE));
  if(!it.bought&&(it.available||holds[it.id])){
    const bb=el('button','buynow',holds[it.id]?'Mark as bought':'Buy now');bb.type='button';
    bb.onclick=()=>{if(!it.direct){openBuy(it.id);return}if(!cart.includes(it.id))toggle(it.id);openCart()};
    gb.appendChild(bb);
  }
  c.append(media,gb);return c;
}

function render(){
  document.title=data.title;
  $('title').textContent=data.title;
  $('message').textContent=data.message;
  $('when').textContent=data.date?new Date(data.date+'T00:00:00').toLocaleDateString(undefined,{day:'numeric',month:'long',year:'numeric'}):'';
  const total=data.items.length,gone=data.items.filter(i=>i.bought).length;
  const units=data.items.reduce((s,i)=>s+i.qty,0),taken=data.items.reduce((s,i)=>s+i.got,0);
  $('progress').hidden=total===0;
  $('fill').style.width=units?(taken/units*100)+'%':'0';
  $('ptext').textContent=taken+' of '+units+' gifts chosen';
  $('toolbar').hidden=total===0;
  $('c-all').textContent=total||'';$('c-open').textContent=total-gone||'';$('c-gone').textContent=gone||'';
  for(const b of $('chips').children)b.setAttribute('aria-pressed',b.dataset.f===filter);
  for(const b of document.querySelectorAll('.views button'))b.setAttribute('aria-pressed',b.dataset.v===layout);
  const q=query.trim().toLowerCase();
  let list=data.items.filter(i=>(filter==='all'||(filter==='open'&&!i.bought)||(filter==='gone'&&i.bought))&&(!q||(i.title+' '+i.site).toLowerCase().includes(q)));
  const s=$('sort').value;
  if(s==='low')list.sort((a,b)=>(a.amount??1e12)-(b.amount??1e12));
  else if(s==='high')list.sort((a,b)=>(b.amount??-1)-(a.amount??-1));
  else list.sort((a,b)=>(a.bought?1:0)-(b.bought?1:0));
  const grid=$('grid');grid.textContent='';grid.className='grid'+(layout==='list'?' list':'');
  for(const it of list)grid.appendChild(card(it));
  const em=$('empty');
  em.hidden=list.length>0;
  em.textContent=total===0?'No gifts have been added yet. Please check back soon.':'No gifts match. Try a different word or filter.';
  renderBar();
}

function toggle(id){
  const adding=!cart.includes(id);
  cart=adding?[...cart,id]:cart.filter(x=>x!==id);
  saveCart();say(adding?'Added to your cart':'Removed from your cart');
  render();
  if(qvId===id&&$('qv').open)fillQV();
  if($('dlg').open&&!$('v-cart').hidden)renderCart();
}

/* gift details */
function openQV(id){const g=byId(id);
  if(g&&!g.direct&&!g.bought&&(g.available||holds[id])){openBuy(id);return}
  qvId=id;fillQV();if(!$('qv').open)$('qv').showModal()}
function fillQV(){
  const it=byId(qvId);if(!it){$('qv').close();return}
  const box=$('qv-body');box.textContent='';
  const m=el('div','qv-media');
  if(it.has_image){const img=el('img');img.alt=it.title;img.src='/img/'+it.id;m.appendChild(img)}else m.appendChild(el('span','noimg','No picture'));
  const d=el('div','qv-info');
  d.appendChild(el('h2','',it.title));
  d.appendChild(el('div','qv-price',it.amount!=null?it.price:'Price not set'));
  if(it.direct)m.appendChild(vbadge());
  if(it.qty>1&&!it.bought)d.appendChild(el('p','qv-note',needText(it)+'. Choose how many to buy in your cart.'));
  if(it.voucher&&!it.bought)d.appendChild(el('p','vnote',VNOTE));
  if(it.site){const a=el('a','qv-shop','View at '+it.site+' \u2197');a.href=it.url;a.target='_blank';a.rel='noopener';d.appendChild(a)}
  const inCart=cart.includes(it.id);
  if(it.bought)d.appendChild(el('p','qv-note','This gift has already been chosen by another guest.'));
  else if(!it.available)d.appendChild(el('p','qv-note',it.held?'Another guest is buying this gift right now.':'This gift is not available right now.'));
  else{
    const b=el('button',inCart?'ghost wide':'primary wide',inCart?'Remove from cart':'Add to cart \u00b7 '+it.price);b.type='button';b.onclick=()=>toggle(it.id);d.appendChild(b);
    if(inCart){const v=el('button','primary wide','View cart');v.type='button';v.style.marginTop='8px';v.onclick=()=>{$('qv').close();openCart()};d.appendChild(v)}
    d.appendChild(el('p','qv-note','Pay right here. It goes to the couple’s delivery address automatically.'));
  }
  box.append(m,d);
}

/* cart and checkout */
function setStep(n){
  $('steps').hidden=n<0;
  [...$('steps').children].forEach((li,i)=>li.className=i<n?'done':(i===n?'now':''));
}
function showView(name){for(const v of ['cart','pay','done'])$('v-'+v).hidden=v!==name}
function showPane(p){pane=p;$('p-details').hidden=p!=='details';$('p-card').hidden=p!=='card';setStep(p==='details'?1:2)}
function renderBar(){
  const c=cartInfo(),n=c.items.reduce((s,i)=>s+howMany(i),0);
  $('ccount').hidden=n===0;$('ccount').textContent=n;
  const b=$('cartbar');b.hidden=n===0||$('dlg').open||$('qv').open;
  b.textContent='';
  b.append(el('span','',n+(n===1?' gift':' gifts')+' in cart'),el('b','',c.mixed?'View cart':'View cart \u00b7 '+money(c.sum,c.cur)));
}
function renderCart(){
  const c=cartInfo();
  const box=$('lines');box.textContent='';
  if(!c.items.length){
    const e=el('div','cart-empty');e.append(el('p','','Your cart is empty.'));
    const b=el('button','ghost','Browse gifts');b.type='button';b.onclick=()=>$('dlg').close();e.appendChild(b);box.appendChild(e);
  }
  for(const it of c.items){
    const row=el('div','line');
    if(it.has_image){const img=el('img');img.alt='';img.src='/img/'+it.id;row.appendChild(img)}else row.appendChild(el('div','ph'));
    const t=el('div','t');t.append(el('b','',it.title),el('span','',it.price));
    const rm=el('button','rm','\u00d7');rm.type='button';rm.setAttribute('aria-label','Remove '+it.title);
    rm.onclick=()=>{toggle(it.id)};
    if(it.voucher)t.appendChild(el('small','vnote','The couple receive a 5% voucher for this gift.'));
    if(it.left>1){
      const s=el('div','qstep'),n=howMany(it);
      const b=(label,to,off,aria)=>{const x=el('button','',label);x.type='button';x.disabled=off;x.setAttribute('aria-label',aria);x.onclick=()=>setQty(it.id,to);return x};
      s.append(b('\u2212',n-1,n<=1,'One fewer'),el('b','',n+' of '+it.left),b('+',n+1,n>=it.left,'One more'));
      t.appendChild(s);
    }
    row.append(t,rm);box.appendChild(row);
  }
  $('ctotal').textContent=c.mixed?'\u2014':money(c.sum,c.cur);
  $('cwarn').hidden=!c.mixed;
  $('tocheckout').disabled=!c.items.length||c.mixed;
}
function openCart(){renderCart();showView('cart');setStep(0);if(!$('dlg').open)$('dlg').showModal();renderBar()}
$('cartbtn').onclick=openCart;
$('cartbar').onclick=openCart;
$('x').onclick=()=>$('dlg').close();
$('qv-x').onclick=()=>$('qv').close();
for(const d of ['dlg','qv'])$(d).addEventListener('click',e=>{if(e.target===$(d))$(d).close()});
$('dlg').addEventListener('close',renderBar);
$('qv').addEventListener('close',renderBar);
$('tocheckout').onclick=()=>{
  $('cnotice').textContent='';
  const c=cartInfo();
  $('pay').textContent='Pay '+money(c.sum,c.cur);
  $('derr').textContent='';$('perr').textContent='';
  showView('pay');showPane('details');$('g-name').focus();
};
$('back').onclick=()=>{renderCart();showView('cart');setStep(0)};
$('back2').onclick=()=>{$('perr').textContent='';showPane('details')};

/* gallery controls */
for(const b of $('chips').children)b.onclick=()=>{filter=b.dataset.f;render()};
$('q').addEventListener('input',e=>{query=e.target.value;render()});
$('sort').onchange=render;
for(const b of document.querySelectorAll('.views button'))b.onclick=()=>{layout=b.dataset.v;try{localStorage.setItem('wr_layout',layout)}catch(e){}render()};

/* card fields */
$('c-num').addEventListener('input',e=>{
  const d=e.target.value.replace(/\D/g,'').slice(0,19);
  e.target.value=d.replace(/(.{4})/g,'$1 ').trim();
});
$('c-exp').addEventListener('input',e=>{
  let d=e.target.value.replace(/\D/g,'').slice(0,4);
  if(d.length>2)d=d.slice(0,2)+'/'+d.slice(2);
  e.target.value=d;
});
$('c-cvc').addEventListener('input',e=>{e.target.value=e.target.value.replace(/\D/g,'').slice(0,4)});
$('fill-test').onclick=()=>{
  $('c-num').value='4242 4242 4242 4242';
  const y=(new Date().getFullYear()+3)%100;
  $('c-exp').value='12/'+String(y).padStart(2,'0');$('c-cvc').value='123';
};

$('v-pay').addEventListener('submit',async ev=>{
  ev.preventDefault();
  if(pane==='details'){
    if(!$('g-name').value.trim()){$('derr').textContent='Please enter your name.';$('g-name').focus();return}
    if(!/^[^@\s]+@[^@\s]+\.[^@\s]+$/.test($('g-email').value.trim())){$('derr').textContent='Please enter a valid email address.';$('g-email').focus();return}
    $('derr').textContent='';showPane('card');$('c-num').focus();return;
  }
  const num=$('c-num').value.replace(/\D/g,'');
  if(!TEST.includes(num)){
    $('perr').className='error';
    $('perr').textContent='Test mode only accepts the test cards listed above. Please do not enter a real card.';
    return;
  }
  const c=cartInfo();
  $('pay').disabled=true;$('perr').className='';$('perr').textContent='Processing payment\u2026';
  try{
    const r=await fetch('/api/guest/checkout',{method:'POST',headers:{'X-Registry':'1','Content-Type':'application/json'},body:JSON.stringify({
      slug:SLUG,ids:c.items.map(i=>i.id),qty:Object.fromEntries(c.items.map(i=>[i.id,howMany(i)])),expect_cents:Math.round(c.sum*100),name:$('g-name').value,email:$('g-email').value,message:$('g-msg').value,
      card:{number:num,expiry:$('c-exp').value,cvc:$('c-cvc').value}})});
    const d=await r.json();
    if(d.error){
      $('perr').className='error';$('perr').textContent=d.error;
      if(d.code==='price'){await load();renderCart();$('cnotice').textContent=d.error;showView('cart');setStep(0)}
      if(d.code==='unavailable'){await load();renderCart();showView('cart');setStep(0)}
      return;
    }
    cart=[];saveCart();qtys={};try{localStorage.removeItem('wr_qty_'+SLUG)}catch(e){}
    $('dmsg').textContent='Your payment of '+d.order.total+' was received (test payment). The couple will see your gift and message.';
    const ul=$('dlist');ul.textContent='';
    for(const i of d.order.items)ul.appendChild(el('li','',i.title));
    $('dref').textContent='Reference '+d.order.ref+' \u00b7 '+d.order.payment;
    $('c-num').value='';$('c-exp').value='';$('c-cvc').value='';
    showView('done');setStep(-1);await load();
  }catch(err){$('perr').className='error';$('perr').textContent='Something went wrong. Please try again.'}
  finally{$('pay').disabled=false}
});
$('dclose').onclick=()=>$('dlg').close();
/* gifts bought on the shop's own site */
let holds={},buyId=null,lines=[];
try{holds=JSON.parse(localStorage.getItem('wr_holds_'+SLUG)||'{}')}catch(e){}
const saveHolds=()=>{try{localStorage.setItem('wr_holds_'+SLUG,JSON.stringify(holds))}catch(e){}};
function shopName(it){return it.site||new URL(it.url).hostname.replace('www.','')}
const post=async(path,body)=>(await fetch('/api/guest/'+path,{method:'POST',headers:{'X-Registry':'1','Content-Type':'application/json'},body:JSON.stringify(Object.assign({slug:SLUG},body))})).json();
async function copy(text,btn){
  try{await navigator.clipboard.writeText(text)}catch(e){
    const t=el('textarea');t.value=text;$('buy').appendChild(t);t.select();document.execCommand('copy');t.remove()}
  const was=btn.textContent;btn.textContent='Copied ✓';setTimeout(()=>btn.textContent=was,1400);
}
function buyStep(n){
  const shown=Math.min(n,3);
  for(const x of document.querySelectorAll('#b-flow section'))x.hidden=Number(x.dataset.s)!==n;
  $('b-stepno').textContent='Step '+shown+' of 3';$('b-bar').style.width=(shown/3*100)+'%';
  $('b-err').textContent='';$('buy').scrollTop=0;
}
for(const b of document.querySelectorAll('#buy [data-go]'))b.onclick=()=>buyStep(Number(b.dataset.go));
$('b-next').onclick=()=>buyStep(2);
$('b-close').onclick=()=>$('buy').close();
async function openBuy(id){
  const it=byId(id);if(!it)return;buyId=id;
  if($('qv').open)$('qv').close();
  $('b-title').textContent=it.title;
  $('b-sub').textContent=(it.price?it.price+'. ':'')+'You pay for this on the '+shopName(it)+' website, not here. We will guide you.';
  $('b-flow').hidden=false;$('b-close').hidden=true;buyStep(holds[id]?3:1);$('b-err').textContent='';$('b-ok').checked=false;
  $('b-qtybox').hidden=!(it.left>1);$('b-qty').max=it.left;$('b-qty').value=1;
  $('b-shop').textContent='Open '+shopName(it);$('b-shop').href=it.url;
  $('b-release').hidden=!holds[id];$('b-addr').textContent='Loading address…';
  $('b-shop').hidden=$('b-all').hidden=$('b-done').hidden=$('b-next').hidden=true;
  if(!$('buy').open)$('buy').showModal();
  let d;try{d=await (await fetch('/api/guest/delivery?slug='+encodeURIComponent(SLUG))).json()}catch(e){d={error:'Could not load the address. Close this and try again.'}}
  lines=d.lines||[];$('b-addr').textContent=d.error||'';
  $('b-shop').hidden=$('b-all').hidden=$('b-done').hidden=$('b-next').hidden=!lines.length;
  for(const [label,value] of lines){
    const row=el('div','aline'),t=el('div');t.append(el('small','',label),el('span','',value));
    const b=el('button','ghost','Copy');b.type='button';b.setAttribute('aria-label','Copy '+label);b.onclick=()=>copy(value,b);
    row.append(t,b);$('b-addr').appendChild(row);
  }
}
$('b-all').onclick=()=>copy(lines.map(l=>l[1]).join('\n'),$('b-all'));
let wentShop=false,leftPage=false;
function backFromShop(){
  if(document.hidden||!wentShop||!leftPage||!holds[buyId])return;
  wentShop=leftPage=false;
  if($('buy').open)buyStep(3);
  else paintPending();
}
$('b-shop').onclick=async e=>{
  const id=buyId;wentShop=true;leftPage=false;
  setTimeout(()=>buyStep(3),400);
  const d=await post('hold',{id,token:holds[id]});
  if(d.error){wentShop=false;setTimeout(()=>{buyStep(2);$('b-err').textContent=d.error},450);await load();return}
  holds[id]=d.token;saveHolds();$('b-release').hidden=false;await load();backFromShop();
};
async function release(id){
  try{
    const d=await post('release',{id,token:holds[id]});
    if(d.error){say(d.error);return}
  }catch(e){say('Something went wrong. Please try again.');return}
  delete holds[id];saveHolds();if($('buy').open)$('buy').close();await load();paintPending();
}
$('b-release').onclick=()=>release(buyId);
$('b-form').onsubmit=async e=>{
  e.preventDefault();$('b-done').disabled=true;
  try{
    const d=await post('bought',{id:buyId,token:holds[buyId],qty:$('b-qty').value,name:$('b-name').value,email:$('b-email').value,order_no:$('b-order').value,message:$('b-msg').value,address_ok:$('b-ok').checked});
    if(d.error){$('b-err').textContent=d.error;return}
    delete holds[buyId];saveHolds();
    $('b-title').textContent='Thank you!';$('b-sub').textContent='It’s marked as bought. The couple can see your gift and message.';
    $('b-flow').hidden=true;$('b-close').hidden=false;await load();
  }catch(err){$('b-err').textContent='Something went wrong. Please try again.'}
  finally{$('b-done').disabled=false}
};
$('b-x').onclick=()=>$('buy').close();
$('buy').addEventListener('close',paintPending);
function paintPending(){
  for(const id in holds){const i=byId(id);if(!i||i.bought){delete holds[id];saveHolds()}}
  const ids=Object.keys(holds),box=$('pending');box.hidden=!ids.length;box.textContent='';
  if(!ids.length)return;
  const id=holds[buyId]?buyId:ids[0];  /* ask about the gift just visited */
  const b=el('button','primary','Yes, I bought it');b.type='button';b.onclick=async()=>{await openBuy(id);buyStep(4)};
  const no=el('button','ghost','No, I didn’t');no.type='button';no.onclick=()=>release(id);
  const acts=el('div','acts');acts.append(b,no);
  box.append(el('span','','Did you finish buying “'+byId(id).title+'”?'),acts);
}
document.addEventListener('visibilitychange',()=>{
  if(document.hidden){if(wentShop)leftPage=true}
  else backFromShop();
});
load();
</script></body></html>
'''

# ---------------------------------------------------------------------------
# Visual theme (eucalyptus + brass). Layered on top of BASE_CSS by the assembly
# step below, so the variables here override the plain defaults.
# ---------------------------------------------------------------------------

_SPRIG = (
    "<svg xmlns='http://www.w3.org/2000/svg' viewBox='0 0 120 220' fill='none' "
    "stroke='%s' stroke-width='1.3' stroke-linecap='round'>"
    "<path d='M60 214C57 150 63 80 60 8'/>"
    "<path d='M60 176C32 172 20 150 24 132C48 138 60 154 60 176Z'/>"
    "<path d='M60 176C88 172 100 150 96 132C72 138 60 154 60 176Z'/>"
    "<path d='M60 128C36 122 26 102 30 86C50 92 60 108 60 128Z'/>"
    "<path d='M60 128C84 122 94 102 90 86C70 92 60 108 60 128Z'/>"
    "<path d='M60 80C42 74 36 58 40 46C54 52 60 64 60 80Z'/>"
    "<path d='M60 80C78 74 84 58 80 46C66 52 60 64 60 80Z'/>"
    "<path d='M60 8C52 22 54 34 60 40C66 34 68 22 60 8Z'/>"
    "</svg>"
)


def _sprig(color):
    return "url(\"data:image/svg+xml," + urllib.parse.quote(_SPRIG % color, safe="/:=") + "\")"


THEME_CSS = r"""
:root{
  --bg:#f2f5f2;--surface:#ffffff;--text:#18231f;--muted:#64726b;--line:#dde4df;
  --accent:#2c5a4c;--accent-text:#fff;--error:#a8402f;--ok:#2c7a57;
  --brass:#a98a52;--wash:#e8efea;
  --serif:"Iowan Old Style","Palatino Linotype",Palatino,"Book Antiqua","Hoefler Text",Georgia,serif;
  --shadow:0 1px 2px rgba(24,35,31,.06),0 8px 28px -12px rgba(24,35,31,.18);
  --shadow-lg:0 2px 4px rgba(24,35,31,.08),0 22px 48px -16px rgba(24,35,31,.28);
}
@media (prefers-color-scheme:dark){:root{
  --bg:#0f1614;--surface:#16211e;--text:#eaf1ed;--muted:#9aaaa2;--line:#27352f;
  --accent:#8fc7b3;--accent-text:#0c1a15;--error:#f19584;--ok:#76d3a4;
  --brass:#d3b67e;--wash:#1b2a25;
  --shadow:0 1px 2px rgba(0,0,0,.4),0 8px 28px -12px rgba(0,0,0,.6);
  --shadow-lg:0 2px 4px rgba(0,0,0,.5),0 22px 48px -16px rgba(0,0,0,.7);
}}
body{background:var(--bg);-webkit-font-smoothing:antialiased;letter-spacing:.005em}
h1,h2,#title{font-family:var(--serif)}
.primary{border-radius:999px;padding:13px 22px;letter-spacing:.02em;transition:transform .15s,box-shadow .15s,filter .15s}
.primary:hover:not(:disabled){transform:translateY(-1px);box-shadow:0 8px 20px -8px var(--accent);filter:brightness(1.06)}
.primary:active:not(:disabled){transform:none}
.ghost{border-radius:999px;transition:border-color .15s,background .15s}
.ghost:hover{background:var(--wash)}
.field{border-radius:12px;transition:border-color .15s,box-shadow .15s}
.field:focus{outline:none;border-color:var(--accent);box-shadow:0 0 0 3px color-mix(in srgb,var(--accent) 22%,transparent)}
.card{border-radius:18px;box-shadow:var(--shadow);border-color:transparent;transition:transform .25s cubic-bezier(.2,.7,.2,1),box-shadow .25s}
.card:hover{transform:translateY(-3px);box-shadow:var(--shadow-lg)}
.pic{position:relative;background:#fbfbf9;overflow:hidden}
.pic img{transition:transform .5s cubic-bezier(.2,.7,.2,1);padding:10px}
.card:hover .pic img{transform:scale(1.045)}
.body{padding:14px 16px 16px;gap:5px}
.name{font-size:.97rem;font-weight:600}
.price{font-family:var(--serif);font-size:1.3rem;font-weight:600;color:var(--text)}
.card.gifted{box-shadow:none;border:1px solid var(--line);background:transparent}
.card.gifted:hover{transform:none}
.ribbon{position:absolute;left:12px;top:12px;padding:5px 12px;border-radius:999px;background:var(--text);color:var(--bg);font-size:.76rem;font-weight:600;letter-spacing:.03em;opacity:1!important}
.card.gifted .pic img{filter:grayscale(.85)}
.grid{grid-template-columns:repeat(auto-fill,minmax(230px,1fr));gap:22px}
.toasts{position:fixed;left:50%;bottom:92px;transform:translateX(-50%);display:flex;flex-direction:column;gap:8px;align-items:center;z-index:100;pointer-events:none}
.toast{background:var(--text);color:var(--bg);padding:10px 18px;border-radius:999px;font-size:.88rem;font-weight:600;box-shadow:var(--shadow-lg);animation:tin .25s ease-out}
.toast.out{opacity:0;transform:translateY(6px);transition:.3s}
@keyframes tin{from{opacity:0;transform:translateY(8px)}to{opacity:1;transform:none}}
.chips{display:flex;gap:6px;flex-wrap:wrap}
.pill{padding:8px 15px;border:1px solid var(--line);border-radius:999px;background:var(--surface);font-size:.86rem;font-weight:600;color:var(--muted);transition:.15s}
.pill:hover{border-color:var(--accent);color:var(--text)}
.pill[aria-pressed=true]{background:var(--accent);border-color:var(--accent);color:var(--accent-text)}
.pill small{opacity:.7;font-weight:500;margin-left:5px}
.search{position:relative;flex:1;min-width:180px;max-width:320px}
.search input{width:100%;padding:9px 14px 9px 38px;border:1px solid var(--line);border-radius:999px;background:var(--surface)}
.search input:focus{outline:none;border-color:var(--accent)}
.search svg{position:absolute;left:13px;top:50%;transform:translateY(-50%);width:16px;height:16px;stroke:var(--muted);fill:none;stroke-width:2}
.nomatch{grid-column:1/-1;text-align:center;color:var(--muted);padding:40px 0}
.skel{border-radius:18px;background:var(--surface);box-shadow:var(--shadow);overflow:hidden}
.skel i{display:block;aspect-ratio:1;background:linear-gradient(100deg,var(--wash) 30%,var(--surface) 50%,var(--wash) 70%);background-size:300% 100%;animation:sh 1.4s linear infinite}
.skel b{display:block;height:14px;margin:14px 16px;border-radius:7px;background:var(--wash)}
@keyframes sh{to{background-position:-300% 0}}
#confetti{position:fixed;inset:0;pointer-events:none;z-index:200}
dialog{box-shadow:var(--shadow-lg)}
dialog[open]{animation:dpop .22s ease-out}
@keyframes dpop{from{opacity:0;transform:translateY(10px) scale(.98)}to{opacity:1;transform:none}}
"""

GUEST_CSS = r"""
html{scroll-behavior:smooth}
body{padding:0 0 40px}
.wrap{max-width:1180px;margin:0 auto;padding:0 22px}
.top{position:sticky;top:0;z-index:30;background:color-mix(in srgb,var(--bg) 88%,transparent);backdrop-filter:blur(12px);border-bottom:1px solid color-mix(in srgb,var(--line) 70%,transparent);padding-top:env(safe-area-inset-top)}
.top .wrap{display:flex;align-items:center;justify-content:space-between;height:58px}
.mark{display:flex;align-items:center;gap:9px;font-family:var(--serif);font-weight:600;font-size:1.05rem;text-decoration:none;color:var(--muted)}
.mark i{width:9px;height:9px;transform:rotate(45deg);background:var(--brass);display:block}
.cartbtn{display:inline-flex;align-items:center;gap:8px;padding:8px 16px;border:1px solid var(--line);border-radius:999px;background:var(--surface);font-weight:600;font-size:.9rem;transition:.15s}
.cartbtn:hover{border-color:var(--accent)}
.cartbtn b{min-width:20px;height:20px;padding:0 6px;border-radius:10px;background:var(--accent);color:var(--accent-text);font-size:.75rem;display:grid;place-items:center}
.cartbtn b[hidden]{display:none}
.hero{position:relative;text-align:center;padding:50px 0 28px}
.hero::before,.hero::after{content:"";position:absolute;top:30px;width:64px;height:118px;opacity:.7;background:SPRIG_L center/contain no-repeat}
.hero::before{left:max(0px,calc(50% - 330px));transform:rotate(-14deg)}
.hero::after{right:max(0px,calc(50% - 330px));transform:scaleX(-1) rotate(-14deg)}
.when{font-family:var(--serif);letter-spacing:.22em;text-transform:uppercase;font-size:.76rem;color:var(--brass);margin-bottom:14px}
.when:empty{display:none}
.hero h1{position:relative;font-size:clamp(2.1rem,5.5vw,3.5rem);line-height:1.08;letter-spacing:-.015em;font-weight:400;margin:0 auto 14px;max-width:640px}
.hero p{position:relative;font-family:var(--serif);font-size:1.06rem;line-height:1.6;color:var(--muted);max-width:520px;margin:0 auto;white-space:pre-line}
.hero p:empty{display:none}
.prog{max-width:280px;margin:22px auto 0}
.prog .track{height:3px;border-radius:2px;background:var(--line);overflow:hidden}
.prog .track i{display:block;height:100%;width:0;background:var(--brass);transition:width .5s}
.prog small{display:block;margin-top:8px;font-family:var(--serif);font-style:italic;color:var(--muted)}
.toolbar{position:sticky;top:58px;z-index:20;display:flex;justify-content:space-between;align-items:center;gap:10px 16px;flex-wrap:wrap;padding:12px 0;margin-bottom:8px;background:color-mix(in srgb,var(--bg) 92%,transparent);backdrop-filter:blur(10px)}
.toolbar[hidden]{display:none}
.tl,.tr{display:flex;align-items:center;gap:10px;flex-wrap:wrap}
.tl{flex:1;min-width:0}
.tl .search{flex:1;min-width:150px;max-width:280px}
.tr select{padding:8px 14px;border:1px solid var(--line);border-radius:999px;background:var(--surface);font-size:.88rem}
.views{display:inline-flex;border:1px solid var(--line);border-radius:999px;background:var(--surface);padding:3px}
.views button{border:0;background:transparent;width:34px;height:30px;border-radius:999px;color:var(--muted);display:grid;place-items:center}
.views button[aria-pressed=true]{background:var(--accent);color:var(--accent-text)}
.grid{display:grid;grid-template-columns:repeat(auto-fill,minmax(205px,1fr));gap:20px;padding-top:6px}
.gift{background:var(--surface);border-radius:16px;overflow:hidden;box-shadow:var(--shadow);display:flex;flex-direction:column;transition:transform .25s cubic-bezier(.2,.7,.2,1),box-shadow .25s}
.gift:hover{transform:translateY(-3px);box-shadow:var(--shadow-lg)}
.media{position:relative;aspect-ratio:1/1;background:#fbfbf9;overflow:hidden}
.pic{all:unset;display:block;width:100%;height:100%;cursor:zoom-in;box-sizing:border-box}
.pic:focus-visible{outline:2px solid var(--accent);outline-offset:-2px}
.pic img{width:100%;height:100%;object-fit:contain;padding:14px;box-sizing:border-box;transition:transform .5s cubic-bezier(.2,.7,.2,1)}
.gift:hover .pic img{transform:scale(1.04)}
.noimg{display:grid;place-items:center;height:100%;color:#999;font-size:.85rem}
.qa{position:absolute;right:10px;bottom:10px;width:40px;height:40px;border-radius:50%;border:0;background:var(--surface);color:var(--accent);box-shadow:var(--shadow-lg);display:grid;place-items:center;transition:transform .15s,background .15s}
.qa:hover{transform:scale(1.08)}
.gift.incart .qa{background:var(--accent);color:var(--accent-text)}
.gift.incart{box-shadow:0 0 0 2px var(--accent),var(--shadow)}
.tag{position:absolute;left:10px;top:10px;padding:4px 11px;border-radius:999px;background:var(--text);color:var(--bg);font-size:.74rem;font-weight:600;letter-spacing:.03em}
.gift.gone{box-shadow:none;border:1px solid var(--line);background:transparent}
.gift.gone:hover{transform:none}
.gift.gone .pic img{filter:grayscale(.9);opacity:.6}
.gift.gone .name,.gift.gone .price{color:var(--muted)}
.gb{padding:12px 14px 14px;display:flex;flex-direction:column;gap:3px;flex:1;min-width:0}
.name{all:unset;box-sizing:border-box;cursor:pointer;font-weight:600;font-size:.92rem;line-height:1.3;display:-webkit-box;-webkit-line-clamp:2;-webkit-box-orient:vertical;overflow:hidden}
.name:hover{color:var(--accent)}
.name:focus-visible{outline:2px solid var(--accent);outline-offset:2px;border-radius:4px}
.price{font-family:var(--serif);font-size:1.18rem;font-weight:600}
.lbtn{display:none;padding:8px 16px;border-radius:999px;border:1px solid var(--accent);background:var(--accent);color:var(--accent-text);font-weight:600;font-size:.85rem;white-space:nowrap}
.lbtn.on{background:var(--wash);color:var(--accent)}
.grid.list{grid-template-columns:1fr;gap:10px}
.list .gift{flex-direction:row;align-items:center}
.list .media{width:104px;flex:none}
.list .gb{flex-direction:row;align-items:center;gap:6px 16px;padding:10px 16px 10px 14px;flex-wrap:wrap}
.list .name{flex:1 1 220px;font-size:.95rem}
.list .lbtn{display:inline-block}
.list .qa{display:none}
.empty{text-align:center;color:var(--muted);padding:56px 0;font-family:var(--serif);font-size:1.1rem}
.empty[hidden]{display:none}
.foot{text-align:center;color:var(--muted);font-size:.85rem;padding:56px 0 0}
.foot a{color:var(--accent);font-weight:600}
.cartbar{position:fixed;left:14px;right:14px;bottom:calc(14px + env(safe-area-inset-bottom));z-index:40;display:none;justify-content:space-between;align-items:center;gap:12px;padding:15px 22px;border:0;border-radius:999px;background:var(--accent);color:var(--accent-text);font-weight:600;box-shadow:var(--shadow-lg)}
.cartbar b{font-family:var(--serif);font-size:1.05rem}
.toasts{bottom:90px}
dialog{border:0}
#qv{max-width:760px;border-radius:24px}
#qv[open]{animation:dpop .22s ease-out}
.qv{position:relative;padding:20px}
.qv-body{display:grid;grid-template-columns:1fr 1fr;gap:26px;align-items:center}
.qv-media{aspect-ratio:1;background:#fbfbf9;border-radius:18px;overflow:hidden;display:grid;place-items:center}
.qv-media img{width:100%;height:100%;object-fit:contain;padding:14px;box-sizing:border-box}
.qv-info h2{font-family:var(--serif);font-weight:500;font-size:1.5rem;line-height:1.2;margin:0 0 10px}
.qv-price{font-family:var(--serif);font-size:1.8rem;font-weight:600;margin-bottom:6px}
.qv-shop{display:inline-block;color:var(--accent);font-weight:600;font-size:.9rem;margin-bottom:18px}
.qv-note{color:var(--muted);font-size:.85rem;margin:12px 0 0}
.wide{width:100%}
.close{position:absolute;right:14px;top:10px;z-index:2;width:34px;height:34px;border:0;border-radius:50%;background:var(--wash);font-size:1.4rem;line-height:1;color:var(--muted);display:grid;place-items:center;padding:0}
.close:hover{color:var(--text)}
#dlg{margin:0 0 0 auto;height:100%;max-height:100%;width:100%;max-width:440px;border-radius:24px 0 0 24px}
#dlg[open]{animation:drawer .3s cubic-bezier(.2,.7,.2,1)}
@keyframes drawer{from{transform:translateX(40px);opacity:0}to{transform:none;opacity:1}}
#dlg .dlg{position:relative;padding:26px 24px 30px}
.dlg h2{font-size:1.6rem;font-weight:400;margin:0 0 6px;padding-right:36px}
.dlg .sub{color:var(--muted);margin:0 0 6px;font-size:.92rem}
.opt{opacity:.7}
.steps2{display:flex;gap:6px;list-style:none;padding:0;margin:0 0 22px;counter-reset:s}
.steps2 li{flex:1;counter-increment:s;font-size:.78rem;font-weight:600;color:var(--muted);display:flex;flex-direction:column;gap:6px}
.steps2 li::before{content:"";height:3px;border-radius:2px;background:var(--line)}
.steps2 li.now,.steps2 li.done{color:var(--text)}
.steps2 li.now::before,.steps2 li.done::before{background:var(--accent)}
.steps2[hidden]{display:none}
.line{display:flex;gap:12px;align-items:center;padding:12px 0;border-bottom:1px solid var(--line)}
.line img,.line .ph{width:56px;height:56px;object-fit:contain;background:#fff;border-radius:12px;border:1px solid var(--line);flex:none}
.line .t{flex:1;min-width:0;font-size:.92rem}
.line .t b{display:block;font-weight:600;overflow:hidden;text-overflow:ellipsis;white-space:nowrap}
.line .t span{font-family:var(--serif);font-weight:600}
.line .rm{border:0;background:var(--wash);color:var(--muted);width:30px;height:30px;border-radius:50%;font-size:1.2rem;line-height:1;padding:0}
.line .rm:hover{color:var(--error)}
.cart-empty{text-align:center;color:var(--muted);padding:40px 0}
.total{display:flex;justify-content:space-between;font-family:var(--serif);font-weight:600;font-size:1.4rem;margin:18px 0}
.notice{font-size:.82rem;background:var(--wash);border-radius:12px;padding:12px 14px;color:var(--muted);margin:10px 0 4px}
.notice b{color:var(--text)}
.ghost.sm{margin-top:8px;padding:4px 12px;font-size:.8rem}
.act{margin-top:22px}
#perr,#derr{min-height:1.3em;margin:10px 0 0;font-size:.9rem}
.done{text-align:center;padding:30px 0 10px}
.done .tick{width:60px;height:60px;border-radius:50%;background:var(--brass);color:#fff;font-size:1.8rem;display:flex;align-items:center;justify-content:center;margin:0 auto 14px;box-shadow:0 0 0 8px color-mix(in srgb,var(--brass) 20%,transparent)}
.done h2{font-size:2.2rem;padding:0}
.done ul{text-align:left;padding-left:20px;margin:14px 0}
.done .ref{color:var(--muted);font-size:.85rem}
@media (max-width:760px){.cartbar:not([hidden]){display:flex}body{padding-bottom:80px}}
@media (max-width:640px){
  .wrap{padding:0 14px}
  .hero{padding:34px 0 20px}.hero::before,.hero::after{display:none}
  .grid{grid-template-columns:repeat(2,minmax(0,1fr));gap:12px}
  .gb{padding:10px 12px 12px}.name{font-size:.84rem}.price{font-size:1.05rem}
  .tl .search{max-width:none;flex-basis:100%}
  .toolbar{top:58px}
  .list .media{width:84px}.list .gb{padding:8px 12px}
  #qv{max-width:none;width:100%;margin:auto 0 0;border-radius:24px 24px 0 0;max-height:92vh}
  .qv-body{grid-template-columns:1fr;gap:16px}
  .qv-media{max-height:42vh}
  #dlg{border-radius:0}
}
""".replace("SPRIG_L", _sprig("%23a98a52"))

ADMIN_CSS = ""

COMMON_JS = r"""
(function(){
const mk=(t,c,x)=>{const n=document.createElement(t);if(c)n.className=c;if(x!==undefined)n.textContent=x;return n};
const tw=mk('div','toasts');tw.setAttribute('role','status');document.body.appendChild(tw);
window.toast=function(m){const t=mk('div','toast',m);tw.appendChild(t);
  setTimeout(()=>{t.classList.add('out');setTimeout(()=>t.remove(),320)},2200)};
const SEARCH_SVG='<svg viewBox="0 0 24 24" stroke-linecap="round"><circle cx="11" cy="11" r="7"/><path d="M21 21l-4.3-4.3"/></svg>';
window.__mkSearch=function(ph,cb){
  const w=mk('div','search');w.innerHTML=SEARCH_SVG;
  const i=mk('input');i.type='search';i.placeholder=ph;i.setAttribute('aria-label',ph);
  i.addEventListener('input',()=>cb());w.appendChild(i);return {wrap:w,input:i};
};
window.__mkChips=function(defs,cb){
  const box=mk('div','chips');const btns={};let cur=defs[0][0];
  for(const [key,label] of defs){
    const b=mk('button','pill');b.type='button';b.setAttribute('aria-pressed',key===cur);
    b.append(label,mk('small','',''));
    b.onclick=()=>{cur=key;for(const k in btns)btns[k].setAttribute('aria-pressed',k===cur);cb()};
    btns[key]=b;box.appendChild(b);
  }
  return {box,get:()=>cur,count:(k,n)=>{btns[k].lastChild.textContent=n}};
};
})();
"""

GUEST_JS = r"""
(function(){
const $=id=>document.getElementById(id);
function confetti(){
  const cv=document.createElement('canvas');cv.id='confetti';document.body.appendChild(cv);
  const x=cv.getContext('2d'),W=cv.width=innerWidth,H=cv.height=innerHeight;
  const cs=getComputedStyle(document.documentElement);
  const cols=[cs.getPropertyValue('--brass'),cs.getPropertyValue('--accent'),'#ffffff','#e7d9b8'];
  const P=Array.from({length:140},()=>({x:W/2+(Math.random()-.5)*160,y:H*.55,vx:(Math.random()-.5)*14,vy:-Math.random()*15-4,
    s:Math.random()*7+4,r:Math.random()*6,vr:(Math.random()-.5)*.3,c:cols[Math.random()*cols.length|0]}));
  let t=0;(function f(){x.clearRect(0,0,W,H);t++;
    for(const p of P){p.vy+=.35;p.x+=p.vx;p.y+=p.vy;p.vx*=.99;p.r+=p.vr;
      x.save();x.translate(p.x,p.y);x.rotate(p.r);x.fillStyle=p.c;x.fillRect(-p.s/2,-p.s/4,p.s,p.s/2);x.restore()}
    t<170?requestAnimationFrame(f):cv.remove()})();
}
if(!matchMedia('(prefers-reduced-motion:reduce)').matches){
  new MutationObserver(()=>{if(!$('v-done').hidden)confetti()}).observe($('v-done'),{attributes:true,attributeFilter:['hidden']});
}
})();
"""

ADMIN_JS = r"""
(function(){
const $=id=>document.getElementById(id);
const grid=$('grid');
const open=document.createElement('a');open.className='ghost';open.textContent='Preview';open.target='_blank';open.rel='noopener';open.id='preview';open.href='#';
open.style.textDecoration='none';
$('copy').after(open);
$('copy').addEventListener('click',()=>window.toast('Guest link copied'));
const chips=window.__mkChips([['all','All'],['open','Available'],['gone','Gifted'],['price','Needs a price']],apply);
const srch=window.__mkSearch('Search items',apply);
const tools=document.createElement('div');tools.className='tools';tools.style.display='none';
tools.append(chips.box,srch.wrap);grid.before(tools);
let known=null;
function apply(){
  const q=srch.input.value.trim().toLowerCase(),f=chips.get();
  let n={all:0,open:0,gone:0,price:0},shown=0;
  for(const c of grid.querySelectorAll('.card')){
    const g=c.classList.contains('gifted'),np=!!c.querySelector('.warn');
    n.all++;g?n.gone++:n.open++;if(np)n.price++;
    const ok=(f==='all'||(f==='open'&&!g)||(f==='gone'&&g)||(f==='price'&&np))&&(!q||c.textContent.toLowerCase().includes(q));
    c.style.display=ok?'':'none';if(ok)shown++;
  }
  for(const k in n)chips.count(k,n[k]||'');
  tools.style.display=n.all?'':'none';
  let nm=grid.querySelector('.nomatch');
  if(n.all&&!shown){if(!nm){nm=document.createElement('div');nm.className='nomatch';nm.textContent='Nothing matches that filter.';grid.appendChild(nm)}}
  else if(nm)nm.remove();
  if(known!==null){
    if(n.all>known)window.toast('Item added to your registry');
    else if(n.all<known)window.toast('Item removed');
  }
  known=n.all;
}
new MutationObserver(apply).observe(grid,{childList:true});
for(const id of ['title','message'])$(id).addEventListener('change',()=>window.toast('Saved'));
$('wdate').addEventListener('change',async()=>{await api('/api/settings',{date:$('wdate').value});window.toast('Wedding date saved')});
$('listed').addEventListener('change',async()=>{await api('/api/settings',{listed:$('listed').checked});window.toast($('listed').checked?'Your registry can be found by search':'Your registry is hidden from search')});
$('logout').addEventListener('click',async()=>{await api('/api/logout');location.href='/'});
const share=document.createElement('button');share.className='ghost';share.type='button';share.textContent='Share';
$('copy').after(share);
share.addEventListener('click',()=>{
  const url=$('glink').value;if(!url)return;
  if(navigator.share){navigator.share({title:document.title,text:'Our wedding registry',url}).catch(()=>{})}
  else window.open('https://wa.me/?text='+encodeURIComponent('Our wedding registry: '+url),'_blank','noopener');
});
})();
"""


def _theme(page, css, js):
    page = page.replace("</style></head>", THEME_CSS + css + "</style></head>", 1)
    return page.replace(
        "</script></body></html>",
        "</script><script>" + COMMON_JS + js + "</script></body></html>", 1)


# The dashboard shows only the shops that earn the couple a voucher.
SHOPS = VOUCHER_PARTNERS


def shop_tiles():
    out = []
    for name, host in SHOPS:
        out.append(
            f'<a class="shop" data-shop="{name}" href="https://{host}" target="_blank" rel="noopener">'
            f'<span class="shop-logo" data-letter="{name[0]}" aria-hidden="true">'
            f'<img src="https://www.google.com/s2/favicons?domain={host}&amp;sz=128" alt="" onerror="this.remove()"></span>'
            f'<span class="shop-text"><b>{name}</b><small>Earns a 5% voucher</small></span></a>')
    return "".join(out)


ADMIN_PAGE = ADMIN_PAGE.replace("__SHOPS__", shop_tiles())
ADMIN_PAGE = ADMIN_PAGE.replace("/*BASE*/", BASE_CSS).replace("__BM__", json.dumps(BOOKMARKLET))
GUEST_PAGE = GUEST_PAGE.replace("/*BASE*/", BASE_CSS)
ADMIN_PAGE = _theme(ADMIN_PAGE, ADMIN_CSS, ADMIN_JS)
GUEST_PAGE = _theme(GUEST_PAGE, GUEST_CSS, GUEST_JS)

# ---------------------------------------------------------------------------
# Public site: landing page, log in / create account, not found
# ---------------------------------------------------------------------------

SITE_CSS = r"""
html{scroll-behavior:smooth}
@media (prefers-reduced-motion:reduce){html{scroll-behavior:auto}}
body{padding:0}
a{color:inherit}
.wrap{max-width:1120px;margin:0 auto;padding:0 22px}
.nav{position:sticky;top:0;z-index:20;background:color-mix(in srgb,var(--bg) 84%,transparent);backdrop-filter:blur(12px);border-bottom:1px solid color-mix(in srgb,var(--line) 70%,transparent)}
.nav .wrap{display:flex;align-items:center;gap:22px;height:68px}
.brand{display:flex;align-items:center;gap:10px;font-family:var(--serif);font-size:1.35rem;font-weight:600;text-decoration:none;letter-spacing:-.01em}
.brand i{width:11px;height:11px;transform:rotate(45deg);background:var(--brass);display:block}
.nav nav{margin-left:auto;display:flex;align-items:center;gap:6px}
.nav nav a.lnk{padding:8px 14px;text-decoration:none;color:var(--muted);font-weight:600;font-size:.94rem;border-radius:999px}
.nav nav a.lnk:hover{color:var(--text);background:var(--wash)}
.btn{display:inline-flex;align-items:center;justify-content:center;gap:8px;padding:12px 24px;border-radius:999px;font-weight:600;text-decoration:none;border:1px solid var(--accent);background:var(--accent);color:var(--accent-text);transition:transform .15s,box-shadow .15s,filter .15s;font-size:.98rem}
.btn:hover{transform:translateY(-1px);box-shadow:0 10px 24px -10px var(--accent);filter:brightness(1.06)}
.btn.alt{background:transparent;color:var(--text);border-color:var(--line)}
.btn.alt:hover{background:var(--wash);box-shadow:none;border-color:var(--accent)}
.btn.sm{padding:9px 18px;font-size:.9rem}
.hero{position:relative;padding:84px 0 96px;overflow:hidden}
.hero::before{content:"";position:absolute;inset:-20% -10% auto -10%;height:120%;background:radial-gradient(ellipse 55% 60% at 78% 30%,var(--wash),transparent 70%);z-index:-1}
.hero .wrap{display:grid;grid-template-columns:1.1fr .9fr;gap:56px;align-items:center}
.kicker{display:inline-flex;align-items:center;gap:10px;font-size:.8rem;letter-spacing:.18em;text-transform:uppercase;color:var(--brass);font-weight:600;margin-bottom:22px}
.kicker::before{content:"";width:34px;height:1px;background:var(--brass)}
.hero h1{font-size:clamp(2.7rem,6vw,4.7rem);line-height:1.03;letter-spacing:-.025em;font-weight:400;margin:0 0 24px}
.hero h1 em{font-style:italic;color:var(--accent)}
.hero p.lead{font-size:1.15rem;color:var(--muted);max-width:30em;margin:0 0 34px;line-height:1.65}
.cta-row{display:flex;gap:12px;flex-wrap:wrap}
.trust{margin-top:34px;display:flex;gap:22px;flex-wrap:wrap;color:var(--muted);font-size:.88rem}
.trust span::before{content:"\2713";color:var(--brass);font-weight:700;margin-right:8px}
.mock{position:relative;height:430px;max-width:430px;margin-left:auto;width:100%}
.mock-card{position:absolute;inset:34px 0 0 22px;background:var(--surface);border-radius:26px;box-shadow:var(--shadow-lg);padding:26px;transform:rotate(2.2deg)}
.mock-card.back{inset:12px 22px 22px 0;transform:rotate(-3.5deg);background:var(--wash);box-shadow:var(--shadow);padding:0}
.mock-head{display:flex;justify-content:space-between;align-items:baseline;gap:10px}
.mock-head b{font-family:var(--serif);font-size:1.5rem;font-weight:500}
.mock-head small,.mock small{color:var(--muted)}
.mock-bar{height:4px;border-radius:2px;background:var(--line);margin:16px 0 6px;overflow:hidden}
.mock-bar i{display:block;height:100%;background:var(--brass);border-radius:2px}
.mock-items{margin-top:20px;display:grid;gap:12px}
.mock-items div{display:flex;align-items:center;gap:14px;padding:10px;border:1px solid var(--line);border-radius:16px}
.mock-items i{width:48px;height:48px;border-radius:12px;flex:none}
.mock-items b{flex:1;font-size:.93rem;font-weight:600}
.mock-items span{font-family:var(--serif);font-weight:600}
.mock-items .done{opacity:.55}
.mock-items .done span{font-size:.75rem;font-family:inherit;color:var(--accent);font-weight:600}
.g1{background:linear-gradient(135deg,#c9d8cf,#7aa396)}
.g2{background:linear-gradient(135deg,#ecdcbc,#c0a26a)}
.g3{background:linear-gradient(135deg,#d6dbe6,#8d9bb8)}
.mock-pill{position:absolute;right:-6px;bottom:6px;background:var(--text);color:var(--bg);border-radius:999px;padding:11px 20px;font-weight:600;font-size:.88rem;box-shadow:var(--shadow-lg)}
section.block{padding:84px 0}
section.tint{background:var(--wash)}
.sec-head{max-width:640px;margin:0 0 44px}
.sec-head h2{font-size:clamp(2rem,4vw,2.9rem);font-weight:400;letter-spacing:-.015em;line-height:1.1;margin:0 0 14px}
.sec-head p{color:var(--muted);font-size:1.08rem;margin:0}
.steps{display:grid;grid-template-columns:repeat(3,1fr);gap:22px}
.step{background:var(--surface);border-radius:22px;padding:30px 28px;box-shadow:var(--shadow)}
.step .n{font-family:var(--serif);font-size:3rem;line-height:1;color:var(--brass);font-weight:400}
.step h3{font-family:var(--serif);font-size:1.35rem;font-weight:600;margin:16px 0 8px}
.step p{margin:0;color:var(--muted)}
.find{display:grid;grid-template-columns:.9fr 1.1fr;gap:56px;align-items:start}
.finder{background:var(--surface);border-radius:26px;box-shadow:var(--shadow-lg);padding:24px}
.finder .search{max-width:none;width:100%}
.finder .search input{padding:15px 18px 15px 46px;font-size:1.02rem}
.finder .search svg{left:17px;width:18px;height:18px}
#results{margin-top:14px;display:grid;gap:8px;min-height:140px;align-content:start}
.res{display:flex;align-items:center;gap:14px;padding:14px 16px;border:1px solid var(--line);border-radius:16px;text-decoration:none;transition:.15s}
.res:hover{border-color:var(--accent);transform:translateX(3px)}
.res b{font-family:var(--serif);font-size:1.15rem;font-weight:600;display:block}
.res small{color:var(--muted)}
.res .go{margin-left:auto;color:var(--accent);font-weight:600;font-size:.9rem;white-space:nowrap}
.res-note{color:var(--muted);text-align:center;padding:34px 10px;font-size:.95rem}
.feats{display:grid;grid-template-columns:repeat(3,1fr);gap:34px 28px}
.feat h3{font-family:var(--serif);font-size:1.25rem;font-weight:600;margin:0 0 6px;display:flex;align-items:center;gap:10px}
.feat h3::before{content:"";width:8px;height:8px;transform:rotate(45deg);border:1px solid var(--brass);flex:none}
.feat p{margin:0;color:var(--muted)}
.band{padding:84px 0}
.band .box{background:var(--accent);color:var(--accent-text);border-radius:32px;padding:64px 40px;text-align:center;position:relative;overflow:hidden}
.band h2{font-size:clamp(2rem,4.4vw,3.2rem);font-weight:400;margin:0 0 14px;letter-spacing:-.015em}
.band p{margin:0 auto 28px;max-width:30em;opacity:.85;font-size:1.08rem}
.band .btn{background:var(--accent-text);color:var(--accent);border-color:var(--accent-text)}
footer.site{border-top:1px solid var(--line);padding:34px 0 46px;color:var(--muted);font-size:.9rem}
footer.site .wrap{display:flex;gap:18px;flex-wrap:wrap;align-items:center;justify-content:space-between}
footer.site a{text-decoration:none;margin-left:18px}
footer.site a:hover{color:var(--text)}
@media (max-width:880px){
  .hero{padding:48px 0 64px}.hero .wrap,.find{grid-template-columns:1fr;gap:40px}
  .mock{margin:0 auto;height:400px}.steps,.feats{grid-template-columns:1fr}
  .nav nav a.lnk.hide-s{display:none}
}
/* log in / create account */
.auth{min-height:100vh;display:grid;grid-template-columns:minmax(0,5fr) minmax(0,6fr)}
.auth-side{position:relative;background:var(--accent);color:var(--accent-text);padding:44px 52px;display:flex;flex-direction:column;overflow:hidden}
.auth-side .brand{color:inherit}
.auth-side .brand i{background:var(--accent-text)}
.auth-side::after{content:"";position:absolute;right:-30px;bottom:-30px;width:300px;height:520px;opacity:.16;background:SPRIG_W center/contain no-repeat;transform:rotate(12deg)}
.auth-side h2{font-family:var(--serif);font-weight:400;font-size:clamp(2rem,3.4vw,3rem);line-height:1.1;letter-spacing:-.015em;margin:auto 0 18px;max-width:11em;position:relative;z-index:1}
.auth-side ul{list-style:none;padding:0;margin:0 0 auto;display:grid;gap:12px;opacity:.9;position:relative;z-index:1}
.auth-side li::before{content:"\2713";margin-right:12px;font-weight:700}
.auth-main{display:flex;align-items:center;justify-content:center;padding:44px 24px}
.auth-card{width:100%;max-width:420px}
.auth-card h1{font-size:2.3rem;font-weight:400;letter-spacing:-.015em;margin:0 0 8px}
.auth-card .sub{color:var(--muted);margin:0 0 26px}
.seg{display:inline-flex;background:var(--wash);border-radius:999px;padding:4px;margin-bottom:26px}
.seg button{border:0;background:transparent;padding:9px 22px;border-radius:999px;font-weight:600;color:var(--muted)}
.seg button[aria-selected=true]{background:var(--surface);color:var(--text);box-shadow:var(--shadow)}
.auth-card form{display:grid;gap:2px}
.auth-card label{margin:14px 0 6px}
.auth-card .hint{font-size:.8rem;color:var(--muted);margin-top:6px}
.auth-card .primary{width:100%;margin-top:22px;padding:15px}
#aerr{min-height:1.4em;margin-top:14px;font-size:.92rem}
.auth-foot{margin-top:22px;text-align:center;font-size:.9rem;color:var(--muted)}
.auth-foot a{color:var(--accent);font-weight:600}
@media (max-width:860px){.auth{grid-template-columns:1fr}.auth-side{display:none}}
.lost{min-height:100vh;display:flex;flex-direction:column;align-items:center;justify-content:center;text-align:center;padding:24px}
.lost h1{font-size:clamp(2.4rem,6vw,4rem);font-weight:400;margin:18px 0 10px}
.lost p{color:var(--muted);margin:0 0 26px}
""".replace("SPRIG_W", _sprig("%23ffffff"))

_FAV = ('<link rel="icon" href="data:image/svg+xml,%3Csvg xmlns=%27http://www.w3.org/2000/svg%27 viewBox=%270 0 32 32%27%3E'
        '%3Crect x=%279%27 y=%279%27 width=%2714%27 height=%2714%27 transform=%27rotate(45 16 16)%27 fill=%27%23a98a52%27/%3E%3C/svg%3E">')

LANDING_PAGE = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="wedding-registry" content="site">
<meta name="description" content="Create a beautiful wedding gift registry from any shop, or find a couple's registry.">
<title>__BRAND__ | Wedding gift registry</title>
__FAV__
<style>
/*BASE*/
</style></head>
<body>
<header class="nav"><div class="wrap">
<a class="brand" href="/"><i></i>__BRAND__</a>
<nav>
<a class="lnk hide-s" href="#how">How it works</a>
<a class="lnk hide-s" href="#find">Find a registry</a>
<a class="lnk" id="nav-login" href="/login">Log in</a>
<a class="btn sm" id="nav-create" href="/signup">Create a registry</a>
</nav></div></header>

<main>
<section class="l-hero">
<div class="l-stickers" aria-hidden="true"><i></i><i></i><i></i><i></i><i></i><i></i></div>
<div class="wrap">
<h1>Say &ldquo;I do&rdquo; to gifts you&rsquo;ll <span>love</span></h1>
<p>Any shop. One link. No double gifts.</p>
<div class="l-cta">
<a class="btn" id="hero-create" href="/signup">Create your registry</a>
<a class="btn alt" href="#find">Find a registry</a>
</div>
</div></section>

<section class="wrap" aria-labelledby="v-title">
<div class="l-voucher">
<div>
<h2 id="v-title"><b>5%</b> back in vouchers</h2>
<small>5% of gifts guests buy through these shops, on up to R15 000 per shop.</small>
</div>
<div class="l-shops">__LSHOPS__</div>
</div></section>

<section class="l-how wrap" id="how">
<h2>Easy as 1, 2, 3</h2>
<ol>
<li><i class="si si-bag" aria-hidden="true"></i><h3>Pick</h3><p>Add gifts from any shop.</p></li>
<li><i class="si si-mail" aria-hidden="true"></i><h3>Share</h3><p>Send guests one link.</p></li>
<li><i class="si si-heart" aria-hidden="true"></i><h3>Celebrate</h3><p>Gifts and messages roll in.</p></li>
</ol>
<ul class="l-chips"><li>Free to set up</li><li>Guests need no account</li><li>No duplicate gifts</li><li>Great on phones</li></ul>
</section>

<section class="l-find" id="find"><div class="wrap">
<h2>Find a couple</h2>
<div class="finder">
<div class="search"><svg viewBox="0 0 24 24" stroke-linecap="round"><circle cx="11" cy="11" r="7"/><path d="M21 21l-4.3-4.3"/></svg><input id="q" type="search" placeholder="Type their names" aria-label="Search for a registry" autocomplete="off"></div>
<div id="results" role="status"><div class="res-note">Type at least two letters to search.</div></div>
</div></div></section>

<section class="wrap"><div class="l-band">
<h2>Ready to start?</h2>
<a class="btn" href="/signup">Create your registry</a>
</div></section>
</main>

<footer class="site"><div class="wrap">
<span>&copy; <span id="yr"></span> __BRAND__</span>
<span><a href="#find">Find a registry</a><a href="/login">Log in</a><a href="/signup">Create a registry</a></span>
</div></footer>

<script>
const $=id=>document.getElementById(id);
$('yr').textContent=new Date().getFullYear();
fetch('/api/me').then(r=>r.json()).then(d=>{
  if(!d.email)return;
  $('nav-login').textContent='Dashboard';$('nav-login').href='/admin';
  $('nav-create').hidden=true;
  $('hero-create').textContent='Go to your dashboard';$('hero-create').href='/admin';
}).catch(()=>{});
function el(t,c,x){const n=document.createElement(t);if(c)n.className=c;if(x!==undefined)n.textContent=x;return n}
function fmt(d){try{return new Date(d+'T00:00:00').toLocaleDateString(undefined,{day:'numeric',month:'long',year:'numeric'})}catch(e){return ''}}
let timer,seq=0;
function note(t){const b=$('results');b.textContent='';b.appendChild(el('div','res-note',t))}
async function search(){
  const q=$('q').value.trim();
  if(q.replace(/\s/g,'').length<2){note('Type at least two letters to search.');return}
  const my=++seq;
  let d;
  try{d=await (await fetch('/api/find?q='+encodeURIComponent(q))).json()}catch(e){note('Search is unavailable right now.');return}
  if(my!==seq)return;
  if(d.error){note(d.error);return}
  if(!d.results.length){note('No registries found for \u201c'+q+'\u201d. Check the spelling, or ask the couple for their link.');return}
  const b=$('results');b.textContent='';
  for(const r of d.results){
    const a=el('a','res');a.href='/r/'+encodeURIComponent(r.slug);
    const t=el('div');t.appendChild(el('b','',r.names));
    t.appendChild(el('small','',[r.date?fmt(r.date):'',r.count+(r.count===1?' gift':' gifts')].filter(Boolean).join(' \u00b7 ')));
    a.append(t,el('span','go','View registry \u2192'));b.appendChild(a);
  }
}
$('q').addEventListener('input',()=>{clearTimeout(timer);timer=setTimeout(search,250)});
</script></body></html>
'''

AUTH_PAGE = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="wedding-registry" content="site">
<title>Log in | __BRAND__</title>
__FAV__
<style>
/*BASE*/
</style></head>
<body>
<div class="auth">
<aside class="auth-side">
<a class="brand" href="/"><i></i>__BRAND__</a>
<h2>Everything your guests need to give well.</h2>
<ul><li>Add gifts from any shop in seconds</li><li>See every gift and message in one place</li><li>One private login, just for you</li></ul>
</aside>
<main class="auth-main"><div class="auth-card">
<div class="seg choose" role="tablist"><button type="button" role="tab" id="t-login"><b>Log in</b><small>I already have an account</small></button><button type="button" role="tab" id="t-signup"><b>Create account</b><small>I’m new here</small></button></div>
<h1 id="h">Welcome back</h1>
<p class="sub" id="sub">Log in to manage your registry.</p>

<form id="f-login" autocomplete="on">
<label for="l-email">Email</label><input class="field" id="l-email" type="email" required autocomplete="email" maxlength="120">
<label for="l-pw">Password</label><input class="field" id="l-pw" type="password" required autocomplete="current-password" maxlength="200">
<button class="primary" type="submit" id="l-go">Log in</button>
</form>

<form id="f-signup" autocomplete="on" hidden>
<label for="s-names">Your names</label><input class="field" id="s-names" required maxlength="80" placeholder="Thandi &amp; Sipho" autocomplete="off">
<label for="s-date">Wedding date <span style="opacity:.7">(optional)</span></label><input class="field" id="s-date" type="date">
<label for="s-email">Email</label><input class="field" id="s-email" type="email" required autocomplete="email" maxlength="120">
<label for="s-pw">Password</label><input class="field" id="s-pw" type="password" required minlength="8" autocomplete="new-password" maxlength="200">
<div class="hint">At least 8 characters.</div>
<div id="s-delivery"></div>
<button class="primary" type="submit" id="s-go">Create my registry</button>
</form>

<div class="error" id="aerr" role="alert"></div>
<div class="auth-foot" id="foot"></div>
</div></main>
</div>
<script>
const $=id=>document.getElementById(id);
let mode='login';
function setMode(m,push){
  mode=m;
  $('f-login').hidden=m!=='login';$('f-signup').hidden=m!=='signup';
  $('t-login').setAttribute('aria-selected',m==='login');$('t-signup').setAttribute('aria-selected',m==='signup');
  $('h').textContent=m==='login'?'Welcome back':'Create your registry';
  $('sub').textContent=m==='login'?'Enter the email and password you signed up with.':'No account yet? Fill this in to make one. It’s free.';
  document.title=(m==='login'?'Log in':'Create a registry')+' | __BRAND__';
  $('aerr').textContent='';
  $('foot').innerHTML=m==='login'?'New here? <a href="/signup" id="sw">Create an account</a><br>A guest? <a href="/#find">Find a couple\u2019s registry</a>':'Already have a registry? <a href="/login" id="sw">Log in</a>';
  if(push)history.replaceState(null,'',m==='login'?'/login':'/signup');
  const sw=$('sw');if(sw)sw.onclick=e=>{e.preventDefault();if(mode==='login')$('t-signup').click();else $('t-login').click()};
  setTimeout(()=>(m==='login'?$('l-email'):$('s-names')).focus(),0);
}
$('t-login').onclick=()=>setMode('login',true);
$('t-signup').onclick=()=>setMode('signup',true);
async function send(path,body,btn,label){
  btn.disabled=true;btn.textContent='One moment\u2026';$('aerr').textContent='';
  try{
    const r=await fetch(path,{method:'POST',headers:{'X-Registry':'1','Content-Type':'application/json'},body:JSON.stringify(body)});
    const d=await r.json();
    if(d.error){$('aerr').textContent=d.error;btn.disabled=false;btn.textContent=label;return}
    location.href='/admin';
  }catch(e){$('aerr').textContent='Something went wrong. Please try again.';btn.disabled=false;btn.textContent=label}
}
$('f-login').addEventListener('submit',e=>{e.preventDefault();send('/api/login',{email:$('l-email').value,password:$('l-pw').value},$('l-go'),'Log in')});
$('f-signup').addEventListener('submit',e=>{e.preventDefault();send('/api/signup',{names:$('s-names').value,date:$('s-date').value,email:$('s-email').value,password:$('s-pw').value,delivery:window.dlv.get()},$('s-go'),'Create my registry')});
setMode(location.pathname==='/signup'?'signup':'login',false);
</script></body></html>
'''

NOTFOUND_PAGE = r'''<!DOCTYPE html>
<html lang="en"><head><meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="wedding-registry" content="site">
<title>Not found | __BRAND__</title>
__FAV__
<style>
/*BASE*/
</style></head>
<body><div class="lost">
<a class="brand" href="/"><i></i>__BRAND__</a>
<h1>We couldn&rsquo;t find that page.</h1>
<p>The registry link may be mistyped, or the couple may have changed it.</p>
<div class="cta-row"><a class="btn" href="/#find">Find a registry</a><a class="btn alt" href="/">Back to home</a></div>
</div></body></html>
'''


def _site(page, js=""):
    page = page.replace("/*BASE*/", BASE_CSS).replace("__FAV__", _FAV)
    return _theme(page.replace("</body></html>", "<script></script></body></html>") if "</script></body></html>" not in page else page, SITE_CSS, js)


LANDING_PAGE = _site(LANDING_PAGE)
AUTH_PAGE = _site(AUTH_PAGE)
NOTFOUND_PAGE = _site(NOTFOUND_PAGE)
for _n in ("ADMIN_PAGE", "GUEST_PAGE", "LANDING_PAGE", "AUTH_PAGE", "NOTFOUND_PAGE"):
    globals()[_n] = globals()[_n].replace("__BRAND__", BRAND).replace("__FAV__", _FAV)


# Premium WishAnywhere presentation layer. This deliberately changes CSS only.
PREMIUM_CSS = r"""
/* -----------------------------------------------------------------------
   EVERMORE PREMIUM VISUAL SYSTEM
   Presentation-only overrides. No registry, account, cart or payment logic
   is changed by this stylesheet.
   ----------------------------------------------------------------------- */
:root{
  --bg:#f7f6f1;
  --surface:#fffefa;
  --text:#20332c;
  --muted:#718078;
  --line:#e5e5dc;
  --accent:#294f42;
  --accent-text:#fffefa;
  --brass:#b0925d;
  --wash:#edf0e9;
  --shadow:0 2px 8px rgba(32,51,44,.045),0 14px 34px -22px rgba(32,51,44,.20);
  --shadow-lg:0 5px 16px rgba(32,51,44,.07),0 28px 64px -28px rgba(32,51,44,.28);
}
@media (prefers-color-scheme:dark){
  :root{
    --bg:#f7f6f1;--surface:#fffefa;--text:#20332c;--muted:#718078;
    --line:#e5e5dc;--accent:#294f42;--accent-text:#fffefa;
    --brass:#b0925d;--wash:#edf0e9;
    --shadow:0 2px 8px rgba(32,51,44,.045),0 14px 34px -22px rgba(32,51,44,.20);
    --shadow-lg:0 5px 16px rgba(32,51,44,.07),0 28px 64px -28px rgba(32,51,44,.28);
  }
}
html{scroll-behavior:smooth}
body{
  background:var(--bg);color:var(--text);
  font-family:Inter,"Avenir Next",Avenir,"Segoe UI",sans-serif;
  -webkit-font-smoothing:antialiased;text-rendering:optimizeLegibility;
  letter-spacing:0;line-height:1.55;
}
h1,h2,h3,.price,.qv-price,.total,.mock-head b,.mock-items span,.step .n{
  font-family:"Iowan Old Style","Palatino Linotype",Palatino,Georgia,serif;
}
::selection{background:#dce6dc;color:#20332c}
:focus-visible{outline:2px solid var(--brass);outline-offset:3px}
.primary,.btn{
  background:var(--accent);color:var(--accent-text);border-color:var(--accent);
  border-radius:7px;box-shadow:0 5px 14px -10px rgba(32,51,44,.65);
  font-weight:650;letter-spacing:.01em;
}
.primary:hover:not(:disabled),.btn:hover{
  transform:translateY(-1px);filter:none;
  box-shadow:0 10px 22px -12px rgba(32,51,44,.75);
}
.ghost,.field,input,textarea,select{border-radius:7px}
.field,input,textarea,select{
  border-color:var(--line);background:var(--surface);color:var(--text);
}
.field:focus,input:focus,textarea:focus,select:focus{
  outline:none;border-color:var(--accent);
  box-shadow:0 0 0 3px rgba(41,79,66,.10);
}
.card,.gift,.step,.finder,.order,.stat,.mock-card{
  border:1px solid var(--line);box-shadow:var(--shadow);
}
.card,.gift{border-radius:10px}
.card:hover,.gift:hover{transform:translateY(-2px);box-shadow:var(--shadow-lg)}
.pic,.media,.qv-media{background:#f1f0e9}
.price,.qv-price{color:var(--text);font-weight:600}
.site,.meta,.muted,.site small{color:var(--muted)}

/* Marketing / home page */
.nav{
  background:rgba(247,246,241,.94);
  border-bottom:1px solid rgba(229,229,220,.9);
  backdrop-filter:blur(16px);
}
.nav .wrap{height:76px}
.brand{font-size:1.55rem;letter-spacing:-.035em}
.brand i{width:10px;height:10px;background:var(--brass)}
.nav nav a.lnk{font-size:.88rem;font-weight:600}
.btn{padding:13px 25px}
.btn.sm{padding:10px 18px}
.hero{
  padding:100px 0 108px;
  background:
    radial-gradient(ellipse 42% 62% at 82% 35%,rgba(211,220,207,.48),transparent 72%),
    linear-gradient(180deg,#f7f6f1 0%,#f4f3ed 100%);
}
.hero::before{display:none}
.hero .wrap{gap:72px}
.kicker{font-size:.72rem;letter-spacing:.2em;color:var(--brass);margin-bottom:25px}
.hero h1{
  max-width:650px;font-size:clamp(3.2rem,6.1vw,5.35rem);
  line-height:.99;letter-spacing:-.045em;margin-bottom:25px;
}
.hero h1 em{color:var(--accent)}
.hero p.lead{font-size:1.08rem;line-height:1.8;max-width:34em;color:#69776f}
.cta-row{gap:14px}
.btn.alt{background:transparent;border-color:#cfd6cf;color:var(--text)}
.trust{gap:18px 25px;font-size:.82rem;margin-top:30px}
.trust span::before{color:var(--brass)}
.mock{height:455px;max-width:460px}
.mock-card{
  border-radius:12px;background:var(--surface);
  padding:30px;transform:rotate(1.2deg);
}
.mock-card.back{background:#e9ede5;border:1px solid #e1e6dd}
.mock-head b{font-size:1.65rem;letter-spacing:-.025em}
.mock-items{gap:10px}
.mock-items div{border-radius:8px;background:#fffefa;padding:11px}
.mock-items i{border-radius:7px}
.mock-pill{background:var(--accent);border-radius:5px;letter-spacing:.02em}
section.block{padding:100px 0}
section.tint{background:#eff0e9}
.sec-head{max-width:700px;margin-bottom:48px}
.sec-head h2{font-size:clamp(2.25rem,4vw,3.25rem);letter-spacing:-.035em;line-height:1.08}
.sec-head p{font-size:1rem;line-height:1.75}
.steps{gap:18px}
.step{border-radius:10px;padding:32px 30px;background:var(--surface)}
.step .n{font-size:2.65rem;color:var(--brass)}
.step h3{font-size:1.45rem;letter-spacing:-.02em}
.step p,.feat p{font-size:.94rem;line-height:1.75}
.find{gap:70px}
.finder{border-radius:10px;padding:25px;background:var(--surface)}
.finder .search input{border-radius:7px}
.res{border-radius:7px;padding:15px 16px}
.res:hover{transform:translateY(-1px);background:#fbfbf7}
.res b{font-size:1.18rem}
.feats{gap:42px 36px}
.feat h3{font-size:1.3rem}
.feat h3::before{border-radius:1px}
.band{padding:90px 0}
.band .box{
  border-radius:12px;padding:76px 35px;
  background:linear-gradient(125deg,#294f42,#1f4036);
}
.band h2{font-size:clamp(2.4rem,4.5vw,3.6rem);letter-spacing:-.035em}
.band p{line-height:1.75}
.band .btn{border-radius:7px}
footer.site{padding:36px 0 48px}
footer.site a{font-size:.86rem}

/* Guest registry */
.top{
  background:rgba(247,246,241,.96);
  border-bottom:1px solid var(--line);
  backdrop-filter:blur(16px);
}
.top .wrap{height:68px}
.mark{font-size:1.35rem;color:var(--text);letter-spacing:-.025em}
.mark i{width:9px;height:9px}
.cartbtn{border-radius:7px;padding:9px 15px;background:var(--surface)}
.hero{padding:64px 0 42px}
.hero h1{
  font-size:clamp(2.55rem,5vw,4rem);
  line-height:1.04;letter-spacing:-.04em;
}
.hero p{font-size:1.08rem;line-height:1.75;max-width:560px}
.when{font-size:.7rem;letter-spacing:.24em;color:var(--brass)}
.prog{max-width:300px;margin-top:25px}
.prog .track{height:4px;background:#e4e5dc}
.prog .track i{background:var(--brass)}
.prog small{font-family:inherit;font-style:normal;font-size:.78rem;letter-spacing:.02em}
.toolbar{padding:16px 0;margin-bottom:12px}
.pill,.tr select,.search input{border-radius:7px}
.pill{background:var(--surface);padding:8px 13px}
.grid{gap:22px}
.gift{
  border-radius:9px;background:var(--surface);
  overflow:hidden;box-shadow:0 2px 10px rgba(32,51,44,.04);
}
.gift:hover{transform:translateY(-3px)}
.media{aspect-ratio:1.08/1;background:#f3f2ec}
.pic img{padding:18px}
.gb{padding:15px 16px 17px;gap:5px}
.name{font-size:.94rem;line-height:1.42;font-weight:620}
.price{font-size:1.22rem;margin-top:3px}
.qa{width:38px;height:38px;border-radius:7px;background:var(--surface)}
.tag{border-radius:4px;background:var(--accent);font-size:.68rem;letter-spacing:.06em;text-transform:uppercase}
.gift.incart{box-shadow:0 0 0 2px var(--accent),var(--shadow)}
.gift.gone{background:#f2f1eb}
.cartbar{
  border-radius:8px;background:var(--accent);padding:16px 22px;
  box-shadow:0 12px 35px -16px rgba(32,51,44,.65);
}
#qv{border-radius:12px}
.qv{padding:24px}
.qv-media{border-radius:8px}
.qv-info h2{font-size:1.8rem;letter-spacing:-.025em}
.qv-price{font-size:1.9rem}
.close{border-radius:7px}
#dlg{border-radius:12px 0 0 12px}
#dlg .dlg{padding:32px 28px}
.dlg h2{font-size:1.85rem;letter-spacing:-.03em}
.steps2 li::before{height:4px}
.line img,.line .ph{border-radius:7px}
.total{font-size:1.55rem}
.notice{border-radius:7px}
.done .tick{background:var(--accent);border-radius:50%}

/* Account pages */
.auth{background:var(--surface)}
.auth-side{
  background:linear-gradient(150deg,#294f42,#1d3e34);
  padding:52px clamp(30px,5vw,76px);
}
.auth-side h2{font-size:clamp(2.3rem,3.6vw,3.6rem);letter-spacing:-.04em}
.auth-main{padding:56px 28px}
.auth-card{max-width:440px}
.auth-card h1{font-size:2.65rem;letter-spacing:-.04em}
.auth-card .sub{font-size:.96rem;line-height:1.7}
.seg{border-radius:7px;background:#eff0e9}
.seg button{border-radius:5px}
.auth-card label{font-weight:600;color:#53645b}
.auth-card .primary{border-radius:7px}
.auth-foot{line-height:1.7}
.lost .brand{font-size:1.6rem}
.lost h1{letter-spacing:-.04em}
.lost .btn{margin:4px}

/* Responsive refinements */
@media(max-width:880px){
  .hero{padding:64px 0 72px}
  section.block{padding:72px 0}
  .hero .wrap{gap:38px}
  .mock{height:410px}
}
@media(max-width:640px){
  .nav .wrap{height:64px;padding:0 16px}
  .brand{font-size:1.35rem}
  .hero{padding:44px 0 54px}
  .hero h1{font-size:clamp(2.6rem,11vw,3.5rem)}
  .hero p.lead{font-size:1rem}
  .mock{height:365px;max-width:360px}
  .mock-card{padding:20px}
  section.block{padding:64px 0}
  .sec-head{margin-bottom:30px}
  .steps{gap:12px}
  .step{padding:24px}
  .find{gap:28px}
  .band{padding:56px 0}
  .band .box{padding:48px 22px}
  .top .wrap{height:60px}
  .hero{padding-top:36px}
  .grid{gap:12px}
  .media{aspect-ratio:1/1}
  .gb{padding:11px 12px 13px}
  .name{font-size:.86rem}
  .price{font-size:1.08rem}
}
@media(prefers-reduced-motion:reduce){
  *,*::before,*::after{scroll-behavior:auto!important;transition:none!important;animation:none!important}
}
"""
for _page_name in ("ADMIN_PAGE", "GUEST_PAGE", "LANDING_PAGE", "AUTH_PAGE", "NOTFOUND_PAGE"):
    globals()[_page_name] = globals()[_page_name].replace(
        "</style></head>", PREMIUM_CSS + "</style></head>", 1
    )
# ---------------------------------------------------------------------------
# Delivery address form, voucher pop-up and buy pop-up styling
# ---------------------------------------------------------------------------
FLOW_CSS = r"""
.auth-card form[hidden]{display:none}
#cnote{width:min(440px,92vw);max-height:85vh;overflow:auto;border:1px solid var(--line);border-radius:14px;padding:0;background:var(--surface);color:var(--text);text-align:center}
#cnote .msg{font-family:var(--serif);font-size:1.2rem;color:var(--text);white-space:pre-line;margin:14px 0 20px}
.gift .buynow{display:block;width:100%;margin-top:10px;padding:11px;border:0;border-radius:7px;background:var(--accent);color:var(--accent-text);font-weight:700;cursor:pointer}
.seg.choose{display:grid!important;grid-template-columns:1fr 1fr;gap:10px;background:none!important;padding:0!important;border:0;width:100%}
.seg.choose button{text-align:left;padding:14px!important;border:2px solid var(--line)!important;border-radius:12px!important;background:var(--surface)!important;color:var(--text)!important;cursor:pointer}
.seg.choose button[aria-selected=true]{border-color:var(--accent)!important;background:var(--wash)!important}
.seg.choose b{display:block;font-size:1rem}.seg.choose small{display:block;color:var(--muted);font-weight:400;margin-top:2px}
.seg.choose button[aria-selected=true] b::after{content:" \2713";color:var(--accent)}
.vcard{margin:0 0 24px;padding:18px 24px;border:1px solid var(--line);border-radius:14px;background:var(--surface);box-shadow:var(--shadow)}
.vcard h3{margin:0;font-size:1rem}.vcard p{margin:2px 0 0;font-size:.85rem;color:var(--muted)}
.vrows{display:grid;grid-template-columns:repeat(3,1fr);gap:24px;margin-top:14px}
.vrows b{display:block;font-family:var(--serif);font-size:1.6rem;font-weight:600}
.vrows span{display:block;font-size:.85rem}.vrows small{color:var(--muted)}
.vrows .bar{height:4px;margin:6px 0;border-radius:2px;background:var(--line);overflow:hidden}
.vrows .bar i{display:block;height:100%;background:var(--brass)}
.shop{position:relative}
.vbadge{position:absolute;top:4px;right:4px;display:flex;align-items:center;gap:3px;padding:3px 6px;border-radius:99px;background:#b0925d;color:#1d1608;font-size:.68rem;font-weight:800}
@media(max-width:520px){.seg.choose,.vrows{grid-template-columns:1fr!important}}
#buy,#voucher,#dlv{width:min(480px,94vw);max-height:92vh;overflow:auto;border:1px solid var(--line);border-radius:14px;padding:0;background:var(--surface);color:var(--text)}
.bx{padding:24px;position:relative}.bx h2{margin:0 36px 6px 0;font-size:1.5rem}.bx>p{margin:0 0 14px;color:var(--muted)}
.bx .close{position:absolute;right:12px;top:12px}
.how{padding-left:20px;margin:0}.how li{margin-bottom:22px}.how li>p{margin:2px 0 10px;font-size:.9rem;color:var(--muted)}
.how .primary{display:inline-block;text-decoration:none}
.how [hidden]{display:none!important}
.aline{display:flex;justify-content:space-between;align-items:center;gap:10px;padding:6px 0;border-bottom:1px solid var(--line)}
.aline small{display:block;color:var(--muted);font-size:.75rem}.aline button{padding:5px 12px;font-size:.8rem}
.how label,.dform label{display:block;margin:10px 0 4px;font-size:.85rem}
.how .field,.dform .field{width:100%}
.how .chk,.dform .chk{display:flex;gap:8px;align-items:flex-start;margin:12px 0}
#b-done,#b-release{margin:6px 6px 0 0}
#pending{position:fixed;left:12px;right:12px;bottom:12px;margin:auto;max-width:560px;z-index:30;display:flex;gap:12px;align-items:center;justify-content:space-between;background:var(--surface);border:2px solid var(--brass);border-radius:12px;padding:12px 16px;box-shadow:var(--shadow-lg)}
#pending[hidden]{display:none}
#pending{flex-wrap:wrap}
#pending .acts{display:flex;gap:8px;flex-wrap:wrap}
#pending .acts button{width:auto;margin:0}
.vnote{display:block;margin:6px 0 0;font-size:.78rem;line-height:1.4;color:var(--muted)}
.gift .media .vbadge,.qv-media .vbadge{top:10px;right:10px;z-index:2}
.qv-media{position:relative}
fieldset.dform{border:0;padding:0;margin:14px 0}
.vbig{font-family:var(--serif);font-size:3.4rem;color:var(--accent);line-height:1;margin:0 0 8px}
"""
DELIVERY_JS = r"""
window.mkDelivery=function(box,value){
  const FIELDS=__FIELDS__,OURS=__OURS__,inputs={};
  const f=document.createElement('fieldset');f.className='dform';
  f.innerHTML='<legend><b>Where should gifts be delivered?</b></legend>'
   +'<label class="chk"><input type="radio" name="dm" value="own" checked> Our own address</label>'
   +'<label class="chk"><input type="radio" name="dm" value="evermore"'+(OURS?'':' disabled')+'> __BRAND__ delivery: gifts go to us'+(OURS?'':' (coming soon)')+'</label>'
   +'<p class="hint">Guests see the delivery address when they buy a gift.</p><div></div>';
  const wrap=f.lastChild;
  for(const [key,label,need] of FIELDS){
    const l=document.createElement('label');l.textContent=label+(need?'':' (optional)');
    const i=document.createElement('input');i.className='field';i.maxLength=120;i.required=need;
    i.value=(value&&value[key])||'';l.appendChild(i);wrap.appendChild(l);inputs[key]=i;
  }
  const radios=f.querySelectorAll('input[type=radio]');
  const mode=()=>radios[1].checked?'evermore':'own';
  const sync=()=>{const own=mode()==='own';wrap.hidden=!own;for(const [k,,need] of FIELDS)inputs[k].required=own&&need};
  if(value&&value.mode==='evermore')radios[1].checked=true;
  radios.forEach(r=>r.onchange=sync);sync();box.textContent='';box.appendChild(f);
  return {get(){const o={mode:mode()};for(const k in inputs)o[k]=inputs[k].value;return o}};
};
"""
VOUCHER_HTML = """<dialog id="voucher" aria-labelledby="v-h"><div class="bx">
<p class="vbig">5% back</p><h2 id="v-h">Earn shop vouchers</h2>
<p>Add gifts from Superbalist, Incredible Connection, Dial a Bed, Hirsch’s, Leroy Merlin, Kloppers, Poetry, Nespresso or NetFlorist. Each shop gives you a voucher worth 5% of the gifts guests buy from it through __BRAND__, on up to R15 000 of gifts per shop (up to R750 each).</p>
<button class="primary" type="button" onclick="this.closest('dialog').close()">Start my registry</button>
</div></dialog>"""
AUTH_FLOW_JS = r"""
window.dlv=mkDelivery(document.getElementById('s-delivery'));
(function(){let seen=false;const v=document.getElementById('voucher');
const show=()=>{if(!seen&&!document.getElementById('f-signup').hidden){seen=true;v.showModal()}};
document.getElementById('t-signup').addEventListener('click',show);show();})();
"""
DASH_HTML = """<dialog id="dlv"><form class="bx" id="dlv-form">
<h2>Delivery address</h2><div id="dlv-box"></div><div class="error" id="dlv-err" role="alert"></div>
<button class="primary" type="submit">Save address</button> <button class="ghost" type="button" onclick="this.closest('dialog').close()">Close</button>
</form></dialog>"""
DASH_JS = r"""
(function(){const $=id=>document.getElementById(id);let form,asked=false;
const btn=document.createElement('button');btn.type='button';btn.className='ghost';btn.textContent='Delivery address';
document.querySelector('.meta-row').appendChild(btn);
const card=document.createElement('section');card.className='vcard';card.setAttribute('aria-label','Your vouchers');
card.innerHTML='<h3>Your vouchers</h3><p>5% back from each shop, on up to R15 000 of gifts (R750 per shop).</p><div class="vrows"></div>';
document.querySelector('main').appendChild(card);
const rand=n=>'R'+Math.round(n).toLocaleString('en-US').replace(/,/g,' ');
function open(){form=mkDelivery($('dlv-box'),state.delivery);$('dlv-err').textContent='';$('dlv').showModal()}
btn.onclick=open;
$('dlv-form').onsubmit=async e=>{e.preventDefault();const d=await api('/api/settings',{delivery:form.get()});
  if(d.error){$('dlv-err').textContent=d.error;return}$('dlv').close();window.toast('Delivery address saved');load()};
new MutationObserver(()=>{
  const rows=card.querySelector('.vrows');rows.textContent='';
  for(const v of state.vouchers){
    const d=document.createElement('div');
    d.innerHTML='<span></span><b></b><div class="bar"><i></i></div><small></small>';
    d.querySelector('span').textContent=v.shop;d.querySelector('b').textContent=v.earned;
    d.querySelector('i').style.width=Math.min(100,v.spent/150)+'%';
    d.querySelector('small').textContent=rand(v.spent)+' of R15 000 bought';
    rows.appendChild(d);
  }
  if(!state.delivery&&!asked){asked=true;open()}
}).observe($('s-items'),{childList:true});
})();
"""


# Getting-started tour: bubbles that point at the real buttons. Edit TOUR below to change the wording.
TOUR_CSS = r"""
#tour{position:fixed;inset:0;width:100%;height:100%;max-width:none;max-height:none;margin:0;padding:0;border:0;border-radius:0!important;background:transparent;box-shadow:none;overflow:hidden;animation:none}
#tour::backdrop{background:transparent}
#tour .ring{position:fixed;border:3px solid #b0925d;border-radius:12px;box-shadow:0 0 0 200vmax rgba(10,20,15,.6);pointer-events:none}
#tour .bubble{position:fixed;width:min(360px,calc(100% - 24px));max-height:calc(100% - 24px);overflow:auto;background:var(--surface);color:var(--text);border-radius:14px;padding:18px;box-shadow:0 12px 40px rgba(0,0,0,.35)}
#tour h2{margin:0 0 6px;font-size:1.15rem}
#tour p{margin:0;font-size:.92rem;line-height:1.5}
#tour .tnav{display:flex;align-items:center;gap:8px;margin-top:14px}
#tour .tnav small{margin-right:auto;color:var(--muted)}
#tour .tnav button{width:auto;margin:0}
"""
TOUR_JS = r"""
(function(){const $=id=>document.getElementById(id);
const TOUR=[
 ['header','Your details','Add your title, wedding date and a message to guests.'],
 ['.addbox','Add your gifts here','Install the browser extension to add gifts straight from a shop’s website, or paste a product link.'],
 ['.shops','Earn 5% in vouchers','When a guest buys a gift from one of these shops through __BRAND__, you earn a 5% voucher from that shop, on up to R15 000 of gifts per shop.'],
 ['.vcard','Track your vouchers','See what you have earned from each shop here.'],
 ['.share','Share your link','Preview what guests see, then share the link with them.']
];
const box=document.createElement('dialog');box.id='tour';box.setAttribute('aria-labelledby','tour-h');
box.innerHTML='<div class="ring"></div><div class="bubble"><h2 id="tour-h"></h2><p aria-live="polite"></p><div class="tnav"><small></small><button type="button" class="ghost" data-a="skip">Skip</button><button type="button" class="ghost" data-a="back">Back</button><button type="button" class="primary" data-a="next">Next</button></div></div>';
document.body.appendChild(box);
const q=s=>box.querySelector(s),ring=q('.ring'),bub=q('.bubble'),next=q('[data-a=next]');
let n=0;
const target=()=>document.querySelector(TOUR[n][0]);
function place(){
  if(!box.open)return;
  const r=target().getBoundingClientRect(),vh=box.clientHeight,vw=box.clientWidth,h=bub.offsetHeight,w=bub.offsetWidth;
  ring.style.cssText=`left:${r.left-6}px;top:${r.top-6}px;width:${r.width+12}px;height:${r.height+12}px`;
  let top=r.bottom+16;
  if(top+h>vh-12)top=r.top-h-16>=12?r.top-h-16:vh-h-12;
  top=Math.max(12,top);
  bub.style.top=top+'px';
  if(top>r.top&&top<r.bottom+16)ring.style.height=Math.max(40,top-r.top-4)+'px';  /* tall target: stop the ring above the bubble */
  bub.style.left=Math.max(12,Math.min(vw-w-12,r.left+r.width/2-w/2))+'px';
}
function show(){
  q('h2').textContent=TOUR[n][1];q('p').textContent=TOUR[n][2];
  q('.tnav small').textContent=(n+1)+' of '+TOUR.length;
  q('[data-a=back]').hidden=n===0;next.textContent=n===TOUR.length-1?'Finish':'Next';
  const r=target().getBoundingClientRect(),room=innerHeight-r.height-bub.offsetHeight-16;
  const bar=document.querySelector('.top'),pinned=/sticky|fixed/.test(getComputedStyle(bar).position);
  const min=pinned&&!bar.contains(target())?bar.offsetHeight+12:12;  /* keep clear of the pinned top bar */
  window.scrollBy({top:r.top-Math.max(min,room/2),behavior:'instant'});
  place();next.focus({preventScroll:true});
}
function start(){n=0;$('tab-items').click();box.showModal();show()}
box.addEventListener('click',e=>{
  const a=e.target.dataset.a;
  if(a==='skip')box.close();
  else if(a==='back'){n--;show()}
  else if(a==='next'){if(n===TOUR.length-1)box.close();else{n++;show()}}
});
box.addEventListener('close',()=>{window.scrollTo({top:0,behavior:'instant'});if(state.tour){state.tour=false;api('/api/settings',{tour_done:true})}});
addEventListener('resize',place);addEventListener('scroll',place,{passive:true});
const again=document.createElement('button');again.type='button';again.className='ghost';again.textContent='How it works';
again.onclick=start;document.querySelector('.meta-row').appendChild(again);
let started=false;
new MutationObserver(()=>{
  if(started||!state.tour)return;started=true;
  if($('dlv').open)$('dlv').addEventListener('close',start,{once:true});else start();
}).observe($('s-items'),{childList:true});
})();
"""


def _extend(page, html_part, js):
    js = (DELIVERY_JS + js).replace("__FIELDS__", json.dumps(ADDRESS_FIELDS)).replace(
        "__OURS__", json.dumps(bool(EVERMORE_ADDRESS.strip()))).replace("__BRAND__", BRAND)
    page = page.replace("</style></head>", FLOW_CSS + "</style></head>", 1)
    return page.replace("</body></html>", html_part.replace("__BRAND__", BRAND)
                        + "<script>" + js + "</script></body></html>", 1)


GUEST_PAGE = GUEST_PAGE.replace("</style></head>", FLOW_CSS + """
#buy .bx{font-size:1.15rem;line-height:1.55}
#buy h2{font-size:1.4rem}
#buy .stepno{font-weight:700;margin:14px 0 4px}
#buy .bar{height:10px;border-radius:9px;background:var(--wash);overflow:hidden}
#buy .bar i{display:block;height:100%;background:var(--text)}
#buy h3{font-size:1.5rem;line-height:1.3;margin:18px 0 8px}
#buy .big{display:block;box-sizing:border-box;width:100%;min-height:60px;margin:12px 0 0;font-size:1.2rem;font-weight:700;text-align:center}
#buy a.big{line-height:36px}
#buy .aline span{font-size:1.25rem;font-weight:700}
#buy .aline small{font-size:.95rem}
#buy label,#buy .field{font-size:1.15rem}
#buy .chk input{width:26px;height:26px;flex:none}
#buy ol.todo{padding-left:1.3em}#buy ol.todo li{margin:8px 0}
#buy [hidden]{display:none!important}
#buy .next3{border:3px solid currentColor;border-radius:14px;padding:12px 16px;margin:16px 0 4px}
#buy .next3 strong{font-size:1.25rem}
#buy .next3 p{margin:6px 0 0}
""" + "</style></head>", 1)
AUTH_PAGE = _extend(AUTH_PAGE, VOUCHER_HTML, AUTH_FLOW_JS)
ADMIN_PAGE = _extend(ADMIN_PAGE, DASH_HTML, DASH_JS + TOUR_JS)
ADMIN_PAGE = ADMIN_PAGE.replace("</style></head>", TOUR_CSS + "</style></head>", 1)

DASH_STYLE = r"""
body{padding:0 20px 80px}
main{max-width:1040px;margin:0 auto}
.top{position:sticky;top:0;z-index:6;display:flex;align-items:center;gap:16px;flex-wrap:wrap;margin:0 -20px;padding:12px 20px;background:rgba(247,246,241,.94);backdrop-filter:blur(14px);border-bottom:1px solid var(--line)}
.brandlink{margin-right:auto;text-decoration:none;color:inherit;font-family:var(--serif);font-size:1.3rem}
.brandlink b span{display:none}
.share{display:flex;align-items:center;gap:4px}
.share>span,.share input{display:none}
.top .ghost{border:0;padding:8px 12px;font-size:.88rem;font-weight:600;text-decoration:none;color:var(--accent)}
.top .ghost:hover{background:var(--wash)}
.acct{display:flex;align-items:center;gap:8px;font-size:.82rem;color:var(--muted);border-left:1px solid var(--line);padding-left:12px}
.acct .ghost{color:var(--muted)}
header{padding:36px 0 26px}
#title,#message{display:block;width:100%;border:0;border-radius:6px;background:transparent;box-shadow:none;padding:2px 6px;margin-left:-6px}
#title{font-family:var(--serif);font-size:clamp(1.9rem,4.5vw,2.8rem);line-height:1.2}
#message{color:var(--muted);resize:none;field-sizing:content;max-width:640px}
#title:hover,#message:hover{background:var(--wash)}
#title:focus,#message:focus{background:var(--surface)}
.meta-row{display:flex;gap:8px 22px;flex-wrap:wrap;align-items:center;margin-top:12px;font-size:.86rem;color:var(--muted)}
.meta-row label{display:flex;align-items:center;gap:8px;margin:0}
.meta-row input[type=date]{border:1px solid var(--line);padding:4px 8px}
.meta-row input[type=checkbox]{accent-color:var(--accent);width:16px;height:16px}
.meta-row .ghost{border:0;padding:4px 0;color:var(--accent);text-decoration:underline;text-underline-offset:4px}
.tabrow{display:flex;justify-content:space-between;align-items:center;gap:12px;flex-wrap:wrap;margin-bottom:16px}
.tabs{display:inline-flex;gap:4px;padding:4px;border-radius:999px;background:var(--wash)}
.tab{border:0;border-radius:999px;padding:7px 20px;background:transparent;font-weight:600;color:var(--muted)}
.tab[aria-selected=true]{background:var(--surface);color:var(--text);box-shadow:var(--shadow)}
.stats{display:flex;gap:20px;flex-wrap:wrap;font-size:.86rem;color:var(--muted)}
.stats b{font-family:var(--serif);font-size:1.25rem;color:var(--text)}
.addbox{background:#eaf0e9;border:1px solid #dbe4da;border-radius:24px;padding:26px;margin-bottom:28px}
.addbox h2{margin:0;font-size:1.6rem;font-weight:500}
.lede{margin:2px 0 16px;color:var(--muted);font-size:.92rem}
.way{background:var(--surface);border-radius:16px;padding:20px;box-shadow:var(--shadow)}
.way+.way{margin-top:12px}
.way h3{margin:0;font-family:var(--serif);font-size:1.2rem;font-weight:600}
.way>p{margin:2px 0 14px;color:var(--muted);font-size:.88rem}
.steps{list-style:none;counter-reset:s;margin:0;padding:0;display:grid;gap:16px}
.steps li{counter-increment:s;position:relative;padding-left:40px;font-size:.92rem;min-width:0}
.steps li::before{content:counter(s);position:absolute;left:0;top:-2px;width:27px;height:27px;border-radius:50%;display:grid;place-items:center;background:#eaf0e9;color:var(--accent);font-weight:700;font-size:.82rem}
.steps li>b{display:block;margin-bottom:6px}
.steps li>span{color:var(--muted);font-size:.86rem}
#ext-open{padding:9px 18px}
#add{display:flex;gap:6px;padding:5px;background:#fff;border:1px solid #cfdacf;border-radius:12px}
#add .field{flex:1;min-width:0;border:0;background:transparent;box-shadow:none}
#add:focus-within{border-color:var(--accent);box-shadow:0 0 0 3px rgba(41,79,66,.12)}
#add .primary{white-space:nowrap;border-radius:8px;padding:11px 22px}
#status:not(:empty){margin-top:10px;font-size:.9rem}
.shops{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:10px}
.shop{display:flex;gap:12px;align-items:center;padding:12px;border-radius:12px;border:1px solid var(--line);color:inherit;text-decoration:none;transition:border-color .15s,background .15s}
.shop:hover{border-color:var(--accent);background:#f3f6f2}
.shop-logo{flex:none;position:relative;width:38px;height:38px;border-radius:9px;overflow:hidden;display:grid;place-items:center;background:#eaf0e9;color:var(--accent);font-weight:700}
.shop-logo::before{content:attr(data-letter)}
.shop-logo img{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;padding:4px;background:#fff}
.shop-text{min-width:0}
.shop-text b{display:block;font-size:.9rem;line-height:1.3}
.shop-text small{display:block;font-size:.76rem;color:var(--muted)}
.addmore{display:flex;align-items:center;flex-wrap:wrap;gap:8px 22px;margin-top:12px;font-size:.86rem}
.addmore button{border:0;background:transparent;padding:4px 0;color:var(--accent);font-weight:600;text-decoration:underline;text-underline-offset:5px}
.drophint{margin-left:auto;color:var(--muted)}
@media(hover:none){.drophint{display:none}}
.vcard{margin:44px 0 0}
.tools{display:flex;justify-content:space-between;align-items:center;gap:10px;flex-wrap:wrap;margin-bottom:16px}
.grid{grid-template-columns:repeat(auto-fill,minmax(220px,1fr));gap:18px}
.card .pic{aspect-ratio:1.15/1}
.card .actions{gap:2px;margin-left:-4px}
.card .actions button{border:0;padding:6px 4px;font-size:.78rem;color:var(--accent);font-weight:600}
.card .actions button:hover{background:var(--wash)}
.card .actions button:last-child{margin-left:auto;color:var(--muted)}
.order{background:var(--surface);border-radius:14px;padding:18px 20px;margin-bottom:12px}
.order .head{display:flex;justify-content:space-between;gap:12px;flex-wrap:wrap;font-family:var(--serif);font-size:1.1rem}
.order .meta{font-size:.85rem;color:var(--muted)}
.order ul{margin:10px 0 0;padding-left:18px}
.order .msg{margin-top:10px;padding-left:12px;border-left:3px solid var(--brass);font-family:var(--serif);font-style:italic}
.warn{font-size:.8rem}
.empty{text-align:center;color:var(--muted);padding:32px 0}
@media(max-width:680px){
  body{padding:0 14px 80px}
  .top{margin:0 -14px;padding:8px 14px;gap:4px;position:static}
  .acct{border:0;padding:0}
  .acct #who{display:none}
  .share{order:3;width:100%}
  .addbox{padding:16px 12px;border-radius:18px}
  .way{padding:16px 14px}
  #add{flex-direction:column}
  .shops{grid-template-columns:1fr}
  .drophint{margin-left:0}
}
"""
ADMIN_PAGE = ADMIN_PAGE.replace("</style></head>", DASH_STYLE + "</style></head>", 1)

LAND_STYLE = r"""
.nav nav a{white-space:nowrap}
.l-hero{position:relative;text-align:center;padding:88px 0 96px;overflow:hidden;background:radial-gradient(circle at 12% 20%,#ffe1d3,transparent 38%),radial-gradient(circle at 88% 15%,#e8defa,transparent 40%),radial-gradient(circle at 70% 100%,#fff0bd,transparent 42%),radial-gradient(circle at 20% 100%,#d9eddf,transparent 45%)}
.l-hero .wrap{position:relative}
.l-hero h1{font-size:clamp(2.8rem,7vw,5.4rem);line-height:1.02;letter-spacing:-.035em;max-width:9em;margin:0 auto 18px;font-weight:600}
.l-hero h1 span{display:inline-block;color:#d4553a;font-style:italic;transform:rotate(-4deg)}
.l-hero p{font-size:1.25rem;margin:0 0 30px}
.l-cta{display:flex;gap:12px;justify-content:center;flex-wrap:wrap}
.l-hero .btn,.l-band .btn{border-radius:999px;padding:15px 30px;font-size:1.05rem}
.l-hero .btn.alt{background:#fff}
.l-stickers i{position:absolute;display:grid;place-items:center;width:82px;height:82px;border-radius:26px;background:#fff;box-shadow:var(--shadow-lg);font-style:normal;font-size:2.5rem;rotate:-9deg;animation:l-bob 5s ease-in-out infinite}
.l-stickers i:nth-child(1){left:6%;top:12%}
.l-stickers i:nth-child(2){left:13%;top:46%;rotate:8deg;animation-delay:-1s}
.l-stickers i:nth-child(3){left:5%;bottom:8%;animation-delay:-2s}
.l-stickers i:nth-child(4){right:6%;top:12%;rotate:10deg;animation-delay:-3s}
.l-stickers i:nth-child(5){right:13%;top:46%;animation-delay:-4s}
.l-stickers i:nth-child(6){right:5%;bottom:8%;rotate:7deg;animation-delay:-1.5s}
@keyframes l-bob{50%{translate:0 -14px}}
.l-voucher{display:grid;grid-template-columns:1fr 1.1fr;gap:32px;align-items:center;margin-top:-36px;position:relative;padding:40px;border-radius:40px;background:#ffd86b;color:#2b2410;box-shadow:var(--shadow-lg)}
.l-voucher h2{font-size:clamp(1.7rem,3vw,2.3rem);line-height:1.1;margin:0 0 8px}
.l-voucher h2 b{display:block;font-size:3.2em;line-height:1}
.l-voucher p{font-size:1.2rem;margin:0 0 10px}
.l-voucher small{display:block;font-size:.8rem;max-width:34em}
.l-shops{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:12px}
.l-shop{display:flex;flex-direction:column;align-items:center;gap:10px;padding:22px 8px;border-radius:26px;background:#fff;text-align:center;text-decoration:none;font-weight:700;font-size:.9rem;line-height:1.25;transition:transform .2s}
.l-shop:hover{transform:translateY(-6px) rotate(-2deg)}
.l-logo{position:relative;width:64px;height:64px;border-radius:18px;display:grid;place-items:center;overflow:hidden;background:#fff3cc;font-size:1.8rem}
.l-logo img{position:absolute;inset:0;width:100%;height:100%;object-fit:contain;padding:6px;background:#fff}
.l-how{text-align:center;padding-top:84px;padding-bottom:72px}
.l-how h2,.l-find h2,.l-band h2{font-size:clamp(2rem,4vw,3rem);margin:0 0 30px;letter-spacing:-.025em}
.l-how ol{list-style:none;padding:0;margin:0 0 28px;display:grid;grid-template-columns:repeat(3,1fr);gap:18px}
.l-how li{padding:30px 18px;border-radius:32px;background:#ffe4d8}
.l-how li:nth-child(2){background:#eae2fb}
.l-how li:nth-child(3){background:#dcefe1}
.l-how li i{font-style:normal;font-size:3.4rem}
.l-how h3{font-size:1.6rem;margin:8px 0 2px}
.l-how li p{margin:0}
.l-chips{list-style:none;padding:0;margin:0;display:flex;gap:10px;justify-content:center;flex-wrap:wrap}
.l-chips li{padding:9px 16px;border-radius:999px;background:#fff;border:1px solid var(--line);font-weight:600;font-size:.9rem}
.l-find{text-align:center;padding:64px 0;background:#eaf0e9}
.l-find .finder{max-width:620px;margin:0 auto;text-align:left;border-radius:26px}
.l-find #results{min-height:0}
.l-find .res-note{padding:14px}
.l-band{margin:72px 0;padding:56px 24px;border-radius:40px;text-align:center;background:linear-gradient(120deg,#ffd9cb,#e8defa)}
@media(max-width:980px){.l-stickers{display:none}}
@media(max-width:780px){
  .l-hero{padding:52px 0 76px}
  .l-voucher{grid-template-columns:1fr;padding:28px 18px;margin-left:14px;margin-right:14px;text-align:center}
  .l-voucher small{margin:auto}
  .l-how ol{grid-template-columns:1fr}
  .l-band{margin-left:14px;margin-right:14px}
}
.l-stickers i:nth-child(1){background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M3%207h5.2C6%205.5%206.5%202.5%209%202.5c1.6%200%202.5%201.7%203%203%20.5-1.3%201.4-3%203-3%202.5%200%203%203%20.8%204.5H21v4H13V8h-2v3H3zM4%2012h7v9H4zM13%2012h7v9h-7z%27/%3E%3C/svg%3E") center/54% no-repeat}
.l-stickers i:nth-child(2){background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M3%203h7l-.5%206a3%203%200%200%201-2%202.6V19h2.500v2h-7v-2H5.500v-7.4a3%203%200%200%201-2-2.6zM14%203h7l-.5%206a3%203%200%200%201-2%202.600V19H21v2h-7v-2h2.500v-7.4a3%203%200%200%201-2-2.6z%27/%3E%3C/svg%3E") center/54% no-repeat}
.l-stickers i:nth-child(3){background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M2%205h2v8h7V8h7a4%204%200%200%201%204%204v8h-2v-3H4v3H2zM7.500%207.500a2.500%202.500%200%201%201%200%205%202.500%202.500%200%200%201%200-5z%27/%3E%3C/svg%3E") center/54% no-repeat}
.l-stickers i:nth-child(4){background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cellipse%20cx%3D%2712%27%20cy%3D%276%27%20rx%3D%273%27%20ry%3D%274.500%27%20transform%3D%27rotate%280%2012%2011%29%27/%3E%3Cellipse%20cx%3D%2712%27%20cy%3D%276%27%20rx%3D%273%27%20ry%3D%274.500%27%20transform%3D%27rotate%2872%2012%2011%29%27/%3E%3Cellipse%20cx%3D%2712%27%20cy%3D%276%27%20rx%3D%273%27%20ry%3D%274.500%27%20transform%3D%27rotate%28144%2012%2011%29%27/%3E%3Cellipse%20cx%3D%2712%27%20cy%3D%276%27%20rx%3D%273%27%20ry%3D%274.500%27%20transform%3D%27rotate%28216%2012%2011%29%27/%3E%3Cellipse%20cx%3D%2712%27%20cy%3D%276%27%20rx%3D%273%27%20ry%3D%274.500%27%20transform%3D%27rotate%28288%2012%2011%29%27/%3E%3Ccircle%20cx%3D%2712%27%20cy%3D%2711%27%20r%3D%272.500%27%20fill%3D%27%23fff%27/%3E%3Cpath%20d%3D%27M11%2016h2v7h-2z%27/%3E%3C/svg%3E") center/54% no-repeat}
.l-stickers i:nth-child(5){background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M3%208h14v2h1.500a3.500%203.500%200%200%201%200%207H16a7%207%200%200%201-12%200C3%2015.500%203%2014%203%2012zm14%204v3h1.500a1.500%201.500%200%200%200%200-3zM2%2020h16v2H2zM7%202h2v4H7zM11%202h2v4h-2z%27/%3E%3C/svg%3E") center/54% no-repeat}
.l-stickers i:nth-child(6){background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cg%20fill%3D%27none%27%20stroke%3D%27%232f2a3a%27%20stroke-width%3D%272%27%3E%3Ccircle%20cx%3D%278.5%27%20cy%3D%2715%27%20r%3D%276%27/%3E%3Ccircle%20cx%3D%2715.5%27%20cy%3D%2715%27%20r%3D%276%27/%3E%3C/g%3E%3Cpath%20d%3D%27M6.500%204.5%208%202.500h3L12.500%204.500%209.500%208z%27/%3E%3C/svg%3E") center/54% no-repeat}
i.si-bag{background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M8%207V6a4%204%200%200%201%208%200v1h4l-1%2015H5L4%207zm2%200h4V6a2%202%200%200%200-4%200z%27/%3E%3C/svg%3E") center/52% no-repeat!important;min-width:56px;min-height:56px;border-radius:16px;display:inline-block}
i.si-mail{background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M2%205h20L12%2013zM2%207.500l10%208%2010-8V19H2z%27/%3E%3C/svg%3E") center/52% no-repeat!important;min-width:56px;min-height:56px;border-radius:16px;display:inline-block}
i.si-heart{background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M12%2021S3%2015%203%208.500A4.500%204.500%200%200%201%2012%206a4.500%204.500%200%200%201%209%202.500C21%2015%2012%2021%2012%2021z%27/%3E%3C/svg%3E") center/52% no-repeat!important;min-width:56px;min-height:56px;border-radius:16px;display:inline-block}
"""
LANDING_PAGE = LANDING_PAGE.replace("__LSHOPS__", "".join(
    f'<a class="l-shop" href="https://{host}" target="_blank" rel="noopener"><span class="l-logo" aria-hidden="true">{name[0]}'
    f'<img src="https://www.google.com/s2/favicons?domain={host}&amp;sz=128" alt="" onerror="this.remove()"></span>{name}</a>'
    for name, host in VOUCHER_PARTNERS)).replace("__BRAND__", BRAND).replace("</style></head>", LAND_STYLE + "</style></head>", 1)

DASH_FUN = r"""
.brandlink i{font-style:normal;color:var(--brass);font-size:.8rem}
header{position:relative;text-align:center;margin:22px 0 20px;padding:48px 100px;border-radius:40px;background:radial-gradient(circle at 10% 20%,#ffe1d3,transparent 45%),radial-gradient(circle at 90% 15%,#e8defa,transparent 45%),radial-gradient(circle at 70% 100%,#fff0bd,transparent 50%),radial-gradient(circle at 20% 100%,#d9eddf,transparent 50%),#fff}
header::before,header::after{position:absolute;top:44px;display:grid;place-items:center;width:66px;height:66px;border-radius:22px;background:#fff;box-shadow:var(--shadow-lg);font-size:2rem;rotate:-9deg;animation:bob 5s ease-in-out infinite}
header::before{content:"";left:28px}
header::after{content:"";right:28px;rotate:9deg;animation-delay:-2s}
@keyframes bob{50%{translate:0 -10px}}
#title,#message{text-align:center;margin:0 auto}
#title{font-weight:600;letter-spacing:-.03em}
.meta-row{justify-content:center;margin-top:18px}
.tabs{background:#fff;border:1px solid var(--line)}
.tab[aria-selected=true]{background:var(--accent);color:var(--accent-text)}
.stats{gap:8px}
.stats span{padding:8px 16px;border-radius:999px;background:#ffe4d8;color:var(--text)}
.stats span:nth-child(2){background:#eae2fb}
.stats span:nth-child(3){background:#dcefe1}
.addbox{background:#fff;border:0;border-radius:40px;box-shadow:var(--shadow-lg);padding:30px 24px 24px;text-align:center}
.addbox h2{font-size:clamp(2rem,4vw,2.6rem);letter-spacing:-.025em;font-weight:600}

.lede{margin-bottom:20px}
.way{border-radius:32px;background:#ffe4d8;box-shadow:none;padding:26px 22px;text-align:left}
.way+.way{background:#eae2fb;margin-top:14px}
.way h3{font-size:1.45rem;text-align:center}
.way>p{text-align:center;color:var(--text)}
.steps li>span{color:var(--text)}
.steps li::before{background:#fff}
.shop{flex-direction:column;justify-content:center;gap:8px;padding:18px 8px;border:0;border-radius:24px;background:#fff;text-align:center;transition:transform .2s}
.shop:hover{background:#fff;transform:translateY(-5px) rotate(-2deg)}
.shop-logo{width:56px;height:56px;border-radius:16px;background:#fff3cc;font-size:1.5rem}
#ext-open,#go{border-radius:999px}
#add{border:0;border-radius:22px;padding:8px;align-items:center}
.howmany{display:flex;align-items:center;gap:8px;margin:0;padding:0 8px;border-left:1px solid var(--line);white-space:nowrap;font-size:.86rem;color:var(--muted)}
.howmany input{width:64px;padding:8px;text-align:center}
.qstep{display:flex;align-items:center;gap:8px;margin:8px 0;font-size:.84rem}
.qstep button{width:30px;height:30px;padding:0;border:0;border-radius:50%;background:#eae2fb;font-size:1.1rem;line-height:1;color:var(--text)}
.qstep button:disabled{opacity:.35}
.qstep b{min-width:1.6em;text-align:center;font-size:1rem}
.qstep small{margin-left:auto;padding:3px 10px;border-radius:999px;background:#dcefe1}
.card{border-radius:26px;overflow:hidden}
.card .actions{flex-wrap:wrap}
.empty::before{content:"🛍️";display:block;font-size:3rem;margin-bottom:6px}
.order{border-radius:26px}
.vcard{background:#ffd86b;color:#2b2410;border:0;border-radius:40px;padding:32px 24px;box-shadow:var(--shadow-lg);text-align:center}
.vcard h3{font-size:clamp(1.8rem,3.5vw,2.4rem);margin:0 0 6px}

.vcard p,.vcard small{color:#2b2410}
.vrows>div{background:#fff;border-radius:24px;padding:18px}
.vrows b{font-size:2rem}
dialog:not(#tour){border-radius:28px}
@media(max-width:860px){header{padding:36px 14px}header::before,header::after{display:none}}
@media(max-width:680px){
  .addbox,.vcard{border-radius:28px;padding:22px 12px}
  .way{border-radius:22px;padding:20px 14px}
  .shop{flex-direction:row;justify-content:flex-start;text-align:left;padding:12px}
  .howmany{border:0;justify-content:center}
}
header::before{background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M3%207h5.2C6%205.5%206.5%202.5%209%202.5c1.6%200%202.5%201.7%203%203%20.5-1.3%201.4-3%203-3%202.5%200%203%203%20.8%204.5H21v4H13V8h-2v3H3zM4%2012h7v9H4zM13%2012h7v9h-7z%27/%3E%3C/svg%3E") center/56% no-repeat}
header::after{background:#fff url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cg%20fill%3D%27none%27%20stroke%3D%27%232f2a3a%27%20stroke-width%3D%272%27%3E%3Ccircle%20cx%3D%278.5%27%20cy%3D%2715%27%20r%3D%276%27/%3E%3Ccircle%20cx%3D%2715.5%27%20cy%3D%2715%27%20r%3D%276%27/%3E%3C/g%3E%3Cpath%20d%3D%27M6.500%204.5%208%202.500h3L12.500%204.500%209.500%208z%27/%3E%3C/svg%3E") center/60% no-repeat}
.empty::before{content:""!important;height:56px;background:url("data:image/svg+xml,%3Csvg%20xmlns%3D%27http%3A//www.w3.org/2000/svg%27%20viewBox%3D%270%200%2024%2024%27%20fill%3D%27%232f2a3a%27%3E%3Cpath%20d%3D%27M8%207V6a4%204%200%200%201%208%200v1h4l-1%2015H5L4%207zm2%200h4V6a2%202%200%200%200-4%200z%27/%3E%3C/svg%3E") center/contain no-repeat;opacity:.6}
"""
ADMIN_PAGE = ADMIN_PAGE.replace("</style></head>", DASH_FUN + "</style></head>", 1)
# the guest cart reuses the quantity buttons
GUEST_PAGE = GUEST_PAGE.replace("</style></head>", ".qstep{display:flex;align-items:center;gap:8px;margin-top:6px}.qstep button{width:30px;height:30px;padding:0;border-radius:50%}.qstep button:disabled{opacity:.35}\n</style></head>", 1)

# ---------------------------------------------------------------------------
# Server
# ---------------------------------------------------------------------------

# ---------------------------------------------------------------------------
# Browser extension (Chrome / Edge / Brave). The app serves it as /extension.zip
# ---------------------------------------------------------------------------

# Phone-only styles. Everything sits inside max-width queries, so laptop and desktop views are untouched.
MOBILE_CSS = r"""
@media (max-width:640px){
html body{overflow-x:hidden}
html header.nav .wrap{padding-left:12px;padding-right:12px;gap:8px;flex-wrap:nowrap}
html header.nav nav{gap:6px;flex-wrap:nowrap}
html header.nav nav a{white-space:nowrap;font-size:.85rem;padding:9px 10px}
html header.nav .brandlink,html header.nav a:first-child{font-size:.95rem}
html .shops{grid-template-columns:repeat(3,minmax(0,1fr));gap:8px}
html .shops .shop{flex-direction:column;justify-content:flex-start;text-align:center;gap:6px;padding:10px 4px}
html .shops .shop-text b{font-size:.76rem;overflow-wrap:anywhere}
html .shops .shop-text small{display:none}
html input#title{font-size:1.35rem}
html .chips{flex-wrap:nowrap;width:100%}
html .chips button{flex:1;white-space:nowrap;min-height:44px}
html .field,html select,html textarea{font-size:16px}
html #buy{width:100%;max-width:100%;max-height:92dvh;margin:auto 0 0;border-radius:20px 20px 0 0}
html #buy .bx{padding:20px 16px calc(24px + env(safe-area-inset-bottom,0px))}
html #buy .aline button{min-width:76px;min-height:48px;font-size:1rem}
html #buy .close{width:48px;height:48px}
}
@media (max-width:360px){
html header.nav nav a{font-size:.75rem;padding:8px 6px}
html .shops{grid-template-columns:repeat(2,minmax(0,1fr))}
}
"""
for _name in ("LANDING_PAGE", "ADMIN_PAGE", "GUEST_PAGE", "AUTH_PAGE"):
    globals()[_name] = globals()[_name].replace("</style></head>", MOBILE_CSS + "</style></head>", 1)

# Extra layout polish for touchscreen phones only (portrait and landscape). A computer never
# matches these queries, even with a narrow browser window.
PHONE_CSS = r"""
@media (max-width:640px) and (pointer:coarse), (max-width:950px) and (max-height:500px) and (pointer:coarse){
html{-webkit-text-size-adjust:100%;text-size-adjust:100%}
html input:not([type=checkbox]):not([type=radio]):not(#title),html select,html textarea{font-size:16px}
html button,html select,html .btn{touch-action:manipulation}

/* Pop-ups slide up from the bottom of the screen */
html dialog:not(#tour):not(#dlg){width:100%;max-width:100%!important;margin:auto 0 0;max-height:90vh;max-height:90dvh;border-radius:22px 22px 0 0;overflow:auto;overscroll-behavior:contain}
html dialog:not(#tour) .bx,html dialog:not(#tour) .dlg{padding-bottom:calc(24px + env(safe-area-inset-bottom,0px))}
html #dlg{width:100%;max-width:100%;height:100vh;height:100dvh;max-height:100dvh;margin:0;border-radius:0}
html #dlg .dlg{padding:20px 18px calc(28px + env(safe-area-inset-bottom,0px))}
html #dlg .close{top:8px;right:10px;width:40px;height:40px}
html .steps2{margin-right:48px}
html .steps2 li.done{padding:0;text-align:left}
html #dlg .act button,html #tocheckout{min-height:50px}
html .line .rm{width:42px;height:42px;flex:none}
html .line .t b{white-space:normal}

/* Guest registry */
html .hero .when{margin-bottom:10px}
html main.wrap .hero{padding:28px 0 18px}
html main.wrap .hero h1{font-size:2.25rem}
html .toolbar{display:grid;grid-template-columns:minmax(0,1fr) auto auto;gap:8px;margin:0 -14px 8px;padding:10px 14px;top:calc(60px + env(safe-area-inset-top,0px))}
html .toolbar[hidden]{display:none}
html .toolbar .tl,html .toolbar .tr{display:contents}
html .toolbar .chips{grid-column:1/-1}
html .toolbar .search{min-width:0;max-width:none;width:100%}
html .toolbar .search input{height:44px}
html .toolbar .search input{padding-left:34px;padding-right:6px}
html #sort{width:106px;height:44px;padding:0 6px}
html .views button{width:36px;height:36px}
html .cartbtn{min-height:44px}
html .qa{width:44px;height:44px}
html .gift .buynow{min-height:44px;margin-top:auto}
html .gb .vnote{margin-bottom:8px}
html .grid.list .gift{display:grid;grid-template-columns:104px minmax(0,1fr);align-items:stretch}
html .grid.list .media{width:auto;aspect-ratio:auto;min-height:104px}
html .grid.list .pic{position:absolute;inset:0}
html .grid.list .gb{flex-direction:column;flex-wrap:nowrap;align-items:stretch;gap:4px;padding:12px}
html .grid.list .name{flex:none}

/* Couple's dashboard */
html .top .share .ghost{flex:1;display:inline-flex;align-items:center;justify-content:center;min-height:42px;border:1px solid var(--line)}
html .top .acct .ghost{min-height:42px}
html header{margin:14px 0;padding:22px 14px;border-radius:24px}
html .meta-row{gap:6px 18px}
html .meta-row label,html .meta-row .ghost{min-height:40px}
html .meta-row .datef{width:100%;justify-content:center}
html .tabrow .tabs{display:flex;width:100%}
html .tab{flex:1;min-height:42px}
html .stats{display:grid;grid-template-columns:repeat(3,minmax(0,1fr));width:100%}
html .stats span{display:flex;flex-direction:column;align-items:center;padding:8px 4px;border-radius:14px;font-size:.76rem;text-align:center}
html .addbox h2{font-size:1.7rem}
html .way h3{font-size:1.25rem}
html #add{flex-direction:column;align-items:stretch}
html #add .field{width:100%;min-height:48px;flex:none;text-align:center}
html .howmany{width:100%}
html #add .primary,html #ext-open{width:100%;min-height:48px}
html .addmore button{min-height:40px}
html .tools{gap:8px}
html .tools .chips{display:grid;grid-template-columns:1fr 1fr}
html .tools .search{max-width:none;width:100%;flex:none}
html .tools .search input{height:44px}
html #panel-items .grid{grid-template-columns:minmax(0,1fr);gap:12px}
html #panel-items .card{display:grid;grid-template-columns:96px minmax(0,1fr);align-items:start;border-radius:18px}
html #panel-items .card .pic{aspect-ratio:1/1;margin:12px 0 0 10px;border-radius:12px;font-size:.75rem}
html #panel-items .card .body{padding:12px}
html .qstep button{width:40px;height:40px}
html .card .actions{gap:6px;margin-left:0;padding-top:6px}
html .card .actions button{min-height:40px;padding:6px 10px;background:var(--wash)}
html .card .actions button:last-child{background:transparent}
html #csv{min-height:44px;line-height:28px}
html .order{padding:16px;border-radius:18px;overflow-wrap:anywhere}
html main .vcard{padding:20px 12px}
html .vcard .vrows{gap:8px}
html .vcard .vrows>div{display:grid;grid-template-columns:minmax(0,1fr) auto;align-items:center;gap:0 10px;padding:12px 14px;border-radius:16px;text-align:left}
html .vcard .vrows b{font-size:1.25rem}
html .vcard .vrows .bar,html .vcard .vrows small{grid-column:1/-1}
html .bulk-row{min-height:44px}
html #dlv .bx>button{min-height:48px;margin-top:6px}

/* Home page */
html header.nav .wrap{height:60px}
html .nav nav a{display:inline-flex;align-items:center;min-height:42px}
html .l-hero{padding:36px 0 64px}
html .l-hero h1{font-size:2.65rem}
html .l-cta{flex-direction:column;max-width:320px;margin:0 auto}
html .l-how{padding-top:52px;padding-bottom:48px}
html .l-how ol{gap:10px}
html .l-how ol li{display:grid;grid-template-columns:56px minmax(0,1fr);gap:0 14px;align-items:center;text-align:left;padding:16px;border-radius:22px}
html .l-how ol li i{grid-row:span 2;width:56px;height:56px}
html .l-how h3{margin:0;font-size:1.3rem}
html .l-find{padding:44px 0}
html .l-band{margin-top:44px;margin-bottom:44px;padding:36px 20px}
html footer.site .wrap{flex-direction:column;text-align:center}
html footer.site a{display:inline-block;margin:0 8px;padding:10px 0}

/* Log in and create account */
html .auth-main{align-items:flex-start;padding:20px 18px calc(32px + env(safe-area-inset-bottom,0px))}
html .auth-card .seg.choose{grid-template-columns:1fr 1fr!important;gap:8px;margin-bottom:22px}
html .auth-card .seg.choose button{padding:12px 10px!important}
html .auth-card .seg.choose small{font-size:.74rem;line-height:1.3}
html .auth-card h1{font-size:2.1rem}
html .auth-card .field{min-height:48px}
html .dform input[type=radio]{width:22px;height:22px;flex:none}
@media (max-width:360px){
html header.nav .wrap{padding:0 10px;gap:6px}
html header.nav .brand{font-size:.92rem;gap:6px}
html header.nav .brand i{width:7px;height:7px}
html header.nav nav{gap:2px}
html header.nav nav a.lnk,html header.nav nav a.btn{font-size:.74rem;padding:8px 7px}
}
}
"""
for _name in ("LANDING_PAGE", "ADMIN_PAGE", "GUEST_PAGE", "AUTH_PAGE", "NOTFOUND_PAGE"):
    globals()[_name] = globals()[_name].replace("</style></head>", PHONE_CSS + "</style></head>", 1)

EXT_MANIFEST = """{
  "manifest_version": 3,
  "name": "Add to Wedding Registry",
  "version": "1.6",
  "permissions": ["activeTab", "bookmarks", "scripting"],
  "description": "Adds an Add to registry button to shop websites and sends the product to your wedding registry app.",
  "host_permissions": ["__BASE__/*", "<all_urls>"],
  "background": { "service_worker": "background.js" },
  "action": { "default_title": "Add this page to your wedding registry", "default_popup": "popup.html" },
  "content_scripts": [
    { "matches": ["http://*/*", "https://*/*"], "js": ["content.js"], "run_at": "document_idle" }
  ]
}
"""

EXT_BACKGROUND = r"""var BASE = '__BASE__';
var TOKEN = '__TOKEN__';
var BOOKMARKLET = __BOOKMARKLET__;

function addBookmark(send) {
  chrome.bookmarks.getTree(function (tree) {
    var bar = tree && tree[0] && tree[0].children && tree[0].children[0];
    if (chrome.runtime.lastError || !bar) { send({ error: 'Could not read your bookmarks.' }); return; }
    chrome.bookmarks.search({ title: 'Add to registry' }, function (found) {
      var same = (found || []).filter(function (b) { return b.url === BOOKMARKLET; });
      if (same.length) { send({ ok: true, existed: true }); return; }
      chrome.bookmarks.create({ parentId: bar.id, title: 'Add to registry', url: BOOKMARKLET }, function () {
        if (chrome.runtime.lastError) send({ error: chrome.runtime.lastError.message });
        else send({ ok: true });
      });
    });
  });
}

function call(path, body) {
  return fetch(BASE + path, {
    method: body ? 'POST' : 'GET',
    headers: { 'Content-Type': 'application/json', 'X-Registry': '1', 'Authorization': 'Bearer ' + TOKEN },
    body: body ? JSON.stringify(body) : undefined
  }).then(function (r) { return r.json(); })
    .catch(function () { return { error: "Can't reach your registry app. Is it running?", offline: true }; });
}

// The shop blocks the registry's server, but never blocks you. So the browser (this extension)
// reads the product page and its picture, and the app only receives the finished result.
function b64(buf) {
  var b = new Uint8Array(buf), s = '', i, n = 8192;
  for (i = 0; i < b.length; i += n) s += String.fromCharCode.apply(null, b.subarray(i, i + n));
  return btoa(s);
}

async function fetchPage(url) {
  try {
    var r = await fetch(url, { credentials: 'include', redirect: 'follow',
      headers: { 'Accept': 'text/html,application/xhtml+xml,*/*;q=0.8' } });
    if (!r.ok) return null;
    var ct = r.headers.get('content-type') || '';
    if (ct.indexOf('html') < 0) return null;
    return (await r.text()).slice(0, 800000);
  } catch (e) { return null; }
}

async function shrink(blob) {
  var bmp = await createImageBitmap(blob);
  var k = Math.min(1, 1200 / Math.max(bmp.width, bmp.height));
  var c = new OffscreenCanvas(Math.max(1, Math.round(bmp.width * k)), Math.max(1, Math.round(bmp.height * k)));
  c.getContext('2d').drawImage(bmp, 0, 0, c.width, c.height);
  return c.convertToBlob({ type: 'image/jpeg', quality: 0.88 });
}

function detectMime(buf, fallback) {
  var b = new Uint8Array(buf, 0, Math.min(12, buf.byteLength));
  if (b.length >= 2 && b[0] === 0xff && b[1] === 0xd8) return 'image/jpeg';
  if (b.length >= 4 && b[0] === 0x89 && b[1] === 0x50 && b[2] === 0x4e && b[3] === 0x47) return 'image/png';
  if (b.length >= 4 && b[0] === 0x47 && b[1] === 0x49 && b[2] === 0x46 && b[3] === 0x38) return 'image/gif';
  if (b.length >= 12 && b[0] === 0x52 && b[1] === 0x49 && b[2] === 0x46 && b[3] === 0x46 &&
      b[8] === 0x57 && b[9] === 0x45 && b[10] === 0x42 && b[11] === 0x50) return 'image/webp';
  if (b.length >= 8 && b[4] === 0x66 && b[5] === 0x74 && b[6] === 0x79 && b[7] === 0x70) return 'image/avif';
  var t = (fallback || '').split(';')[0].trim().toLowerCase();
  return /^image\/(jpeg|jpg|png|webp|gif|avif)$/.test(t) ? t : null;
}

async function fetchOneImage(url, creds) {
  try {
    var r = await fetch(url, { credentials: creds });
    if (!r.ok) return null;
    var blob = await r.blob();
    if (!blob.size) return null;
    var buf = await blob.arrayBuffer();
    var type = detectMime(buf, blob.type);
    if (!type) return null;
    if (blob.type !== type) blob = new Blob([buf], { type: type });
    if (blob.size > 1500000) {
      try {
        var small = await shrink(blob);
        if (small && small.size) { blob = small; buf = await blob.arrayBuffer(); type = 'image/jpeg'; }
      } catch (e) { /* keep original if <= 4MB */ }
    }
    if (blob.size > 4000000) return null;
    return 'data:' + type + ';base64,' + b64(buf);
  } catch (e) { return null; }
}

async function fetchImage(imgUrl) {
  if (!imgUrl) return null;
  if (/^data:image\//i.test(imgUrl)) return imgUrl.length <= 5500000 ? imgUrl : null;
  if (!/^https?:/i.test(imgUrl)) return null;
  return (await fetchOneImage(imgUrl, 'omit'))
      || (await fetchOneImage(imgUrl, 'include'))
      || (await fetchOneImage('https://wsrv.nl/?url=' + encodeURIComponent(imgUrl) + '&w=1000&output=jpg', 'omit'));
}

__COLLECT__

// Gets the page (given, or fetched here), asks the app to read it, then downloads the picture here.
// For links we only have as text (pasted, hover): open the page in a background tab so it runs like a normal visit.
function renderPage(url) {
  return new Promise(function (resolve) {
    var tabId = null, done = false, timer = null;
    function finish(v) {
      if (done) return; done = true;
      clearTimeout(timer);
      chrome.tabs.onUpdated.removeListener(onUp);
      if (tabId !== null) chrome.tabs.remove(tabId, function () { void chrome.runtime.lastError; });
      resolve(v);
    }
    function pokeLazy() {
      try {
        window.scrollTo(0, 260);
        var imgs = document.images;
        for (var i = 0; i < imgs.length; i++) {
          if (imgs[i].loading === 'lazy') imgs[i].loading = 'eager';
        }
      } catch (e) {}
    }
    function poll(triesLeft, best) {
      if (done) return;
      chrome.scripting.executeScript({ target: { tabId: tabId }, func: collectPage })
        .then(function (r) {
          var h = (r && r[0] && r[0].result) || null;
          if (h) {
            best = h;
            var hasImg = /property=["'](?:og:image|og:image:secure_url|twitter:image|wr:image)["']/i.test(h);
            var hasPrice = /property=["'](?:product:price:amount|og:price:amount|wr:price)["']/i.test(h) || /"price"\s*:/i.test(h);
            if (hasImg && hasPrice) { finish(h); return; }
          }
          if (triesLeft > 0) setTimeout(function () { poll(triesLeft - 1, best); }, 650);
          else finish(best);
        })
        .catch(function () {
          if (triesLeft > 0) setTimeout(function () { poll(triesLeft - 1, best); }, 650);
          else finish(best);
        });
    }
    function onUp(id, info) {
      if (id !== tabId || info.status !== 'complete') return;
      chrome.tabs.onUpdated.removeListener(onUp);
      chrome.scripting.executeScript({ target: { tabId: tabId }, func: pokeLazy }).catch(function () {});
      setTimeout(function () { poll(11, null); }, 1100);
    }
    chrome.tabs.onUpdated.addListener(onUp);
    chrome.tabs.create({ url: url, active: false }, function (t) {
      if (chrome.runtime.lastError || !t) { finish(null); return; }
      tabId = t.id;
    });
    timer = setTimeout(function () { finish(null); }, 16000);
  });
}

async function prepare(url, html) {
  var fetched = false;
  if (!html) { html = await fetchPage(url); fetched = true; }
  var pv = await call('/api/preview', { url: url, html: html || undefined });
  if (pv.error) {
    if (fetched) {
      var h2 = await renderPage(url);
      if (h2) {
        var pv2 = await call('/api/preview', { url: url, html: h2 });
        if (!pv2.error) { pv = pv2; html = h2; }
      }
    }
    if (pv.error) return { error: pv.error };
  }
  var img = pv.image || null;
  if (!img && pv.image_url) img = await fetchImage(pv.image_url);
  if (fetched && (!img || !pv.price)) {
    var h3 = await renderPage(url);
    if (h3) {
      var pv3 = await call('/api/preview', { url: url, html: h3 });
      if (!pv3.error) {
        var img3 = pv3.image || null;
        if (!img3 && pv3.image_url) img3 = await fetchImage(pv3.image_url);
        if (img3) img = img3;
        if ((!pv.price && pv3.price) || (!img && pv3.image_url) || !html) {
          html = h3;
        }
        if (!pv.price && pv3.price) pv.price = pv3.price;
        if (!pv.title && pv3.title) pv.title = pv3.title;
      }
    }
  }
  return { html: html, pv: pv, image: img };
}

chrome.runtime.onMessage.addListener(function (msg, sender, send) {
  if (msg.type === 'ping') {
    call('/api/ping').then(function (r) { send({ ok: !!r.ok }); });
    return true;
  }
  if (msg.type === 'bookmark') {
    addBookmark(send);
    return true;
  }
  if (msg.type === 'preview') {
    prepare(msg.url, msg.html).then(function (p) {
      if (p.error) { send({ error: p.error }); return; }
      var r = p.pv; r.image = p.image; send(r);
    }).catch(function () { send({ error: 'The extension could not read this page.' }); });
    return true;
  }
  if (msg.type === 'add') {
    (async function () {
      var html = msg.html, img = msg.image_data;
      if (!html || !img) {
        var p = await prepare(msg.url, html);
        if (p.error) { send({ error: p.error }); return; }
        html = p.html; img = p.image;
      }
      send(await call('/api/add', { url: msg.url, html: html || undefined, image_data: img || undefined }));
    })().catch(function () { send({ error: 'The extension could not add this item.' }); });
    return true;
  }
  if (msg.type === 'gather') {
    prepare(msg.url, null).then(function (p) {
      if (p.error) send({ error: p.error });
      else send({ html: p.html, image_data: p.image });
    }).catch(function () { send({ error: 'The extension could not read this page.' }); });
    return true;
  }
});
"""

EXT_CONTENT = r"""(function () {
  var meta = document.querySelector('meta[name="wedding-registry"]');
  if (meta) {
    var own = location.origin === '__BASE__';
    if (meta.content === 'admin' && own) {
      document.documentElement.dataset.wrExtension = '1';
      window.addEventListener('message', function (e) {
        if (e.source !== window || !e.data) return;
        if (e.data.wrRequest === 'bookmark') {
          chrome.runtime.sendMessage({ type: 'bookmark' }, function (r) {
            var result = (chrome.runtime.lastError || !r) ? { error: 'The extension did not answer.' } : r;
            window.postMessage({ wrResponse: 'bookmark', result: result }, location.origin);
          });
        } else if (e.data.wrRequest === 'gather') {
          var id = e.data.id;
          chrome.runtime.sendMessage({ type: 'gather', url: String(e.data.url || '') }, function (r) {
            var result = (chrome.runtime.lastError || !r) ? { error: 'The extension did not answer.' } : r;
            window.postMessage({ wrResponse: 'gather', id: id, result: result }, location.origin);
          });
        }
      });
    }
    return;
  }
  if (window.top !== window || window.__wrLoaded) return;
  window.__wrLoaded = true;

  var ACCENT = '#7b3f6e';
  var FONT = '600 14px/1.2 system-ui, -apple-system, Segoe UI, Roboto, sans-serif';

  function normalize(h) {
    try {
      var u = new URL(h);
      if (u.protocol !== 'http:' && u.protocol !== 'https:') return null;
      if (/\.(jpe?g|png|gif|webp|avif|svg)$/i.test(u.pathname)) return null;
      u.hash = '';
      if (/PLID\d+/i.test(u.pathname)) u.search = '';
      return u.href;
    } catch (e) { return null; }
  }
  function isProduct(h) {
    try {
      var p = new URL(h).pathname;
      return /PLID\d+/i.test(p) || /\/(dp|product|products|p|item|items)\//i.test(p);
    } catch (e) { return false; }
  }
  function send(msg) {
    return new Promise(function (resolve) {
      try {
        chrome.runtime.sendMessage(msg, function (r) {
          if (chrome.runtime.lastError || !r) resolve({ error: "Can't reach your registry app. Is it running?" });
          else resolve(r);
        });
      } catch (e) { resolve({ error: 'The extension was updated. Please refresh this page.' }); }
    });
  }
  function style(el, s) { Object.assign(el.style, s); return el; }

  // The page exactly as your browser sees it: its head (title, picture, price tags) plus any product data.
  __COLLECT__

  var built = false, checking = false;

  function build() {
    built = true;
    var host = document.createElement('div');
    host.style.cssText = 'all:initial;position:fixed;top:0;left:0;width:0;height:0;z-index:2147483647;';
    var root = host.attachShadow({ mode: 'open' });

    var pill = style(document.createElement('button'), {
      position: 'fixed', right: '20px', bottom: '20px', padding: '11px 16px', border: '0',
      borderRadius: '999px', background: ACCENT, color: '#fff', font: FONT, cursor: 'pointer',
      boxShadow: '0 6px 22px rgba(0,0,0,.3)'
    });
    var toastEl = style(document.createElement('div'), {
      position: 'fixed', right: '20px', bottom: '70px', maxWidth: '300px', padding: '10px 14px',
      borderRadius: '10px', color: '#fff', font: FONT, display: 'none', boxShadow: '0 6px 22px rgba(0,0,0,.3)'
    });
    var hb = style(document.createElement('button'), {
      position: 'fixed', padding: '7px 11px', border: '0', borderRadius: '8px', background: ACCENT,
      color: '#fff', font: FONT, cursor: 'pointer', display: 'none', boxShadow: '0 4px 14px rgba(0,0,0,.35)'
    });
    hb.textContent = '+ Registry';
    root.appendChild(pill); root.appendChild(toastEl); root.appendChild(hb);
    document.documentElement.appendChild(host);

    var toastTimer;
    function toast(msg, bad) {
      toastEl.textContent = msg;
      toastEl.style.background = bad ? '#a63a2b' : '#1f6f4a';
      toastEl.style.display = 'block';
      clearTimeout(toastTimer);
      toastTimer = setTimeout(function () { toastEl.style.display = 'none'; }, 4500);
    }
    function label() { return isProduct(location.href) ? '+ Add this item to registry' : '+ Add this page to registry'; }
    function hbLabel() { return '+ Registry'; }
    function add(url, btn, idle, pageHtml) {
      if (!url) { toast('This link cannot be added.', true); return; }
      if (btn.dataset.hold) return;
      btn.dataset.hold = '1';
      btn.textContent = 'Adding\u2026';
      send({ type: 'add', url: url, html: pageHtml || undefined }).then(function (r) {
        if (r.error) {
          delete btn.dataset.hold; btn.textContent = idle(); toast(r.error, true);
        } else {
          btn.textContent = 'Added \u2713'; toast('Added to your registry.', false);
          setTimeout(function () { delete btn.dataset.hold; btn.textContent = idle(); }, 1800);
        }
      });
    }

    pill.textContent = label();
    setInterval(function () { if (!pill.dataset.hold) pill.textContent = label(); }, 1000);
    pill.addEventListener('click', function () { add(normalize(location.href), pill, label, collectPage()); });

    var hoverLink = null, hideTimer = null;
    function hide() { hb.style.display = 'none'; hoverLink = null; }
    function showFor(a) {
      var r = a.getBoundingClientRect();
      if (r.width < 90 || r.height < 90 || r.bottom < 0 || r.top > window.innerHeight) return false;
      hoverLink = a;
      hb.style.display = 'block';
      var w = hb.offsetWidth || 90;
      hb.style.left = Math.max(4, Math.min(window.innerWidth - w - 4, r.right - w - 8)) + 'px';
      hb.style.top = Math.max(4, r.top + 8) + 'px';
      return true;
    }
    document.addEventListener('mouseover', function (e) {
      clearTimeout(hideTimer);
      if (e.target === host) return;
      var a = e.target && e.target.closest ? e.target.closest('a[href]') : null;
      if (a && isProduct(a.href) && normalize(a.href) && showFor(a)) return;
      hideTimer = setTimeout(hide, 250);
    }, true);
    document.addEventListener('scroll', hide, true);
    hb.addEventListener('click', function (e) {
      e.preventDefault(); e.stopPropagation();
      if (hoverLink) add(normalize(hoverLink.href), hb, hbLabel);
    });
  }

  function start() {
    if (built || checking) return;
    checking = true;
    send({ type: 'ping' }).then(function (r) { checking = false; if (r && r.ok) build(); });
  }
  start();
  document.addEventListener('visibilitychange', function () { if (!document.hidden) start(); });
})();
"""

EXT_POPUP_HTML = """<!DOCTYPE html>
<html><head><meta charset="utf-8"><title>Add to registry</title>
<style>
:root{--bg:#fff;--text:#25222b;--muted:#6d6877;--line:#e0dce6;--accent:#7b3f6e;--accent-text:#fff;--err:#a63a2b;--ok:#2f7d58}
@media (prefers-color-scheme:dark){:root{--bg:#231f28;--text:#f1eef5;--muted:#a39dae;--line:#3a3442;--accent:#d59ac6;--accent-text:#1d1220;--err:#f08b7a;--ok:#6fcf9f}}
*{box-sizing:border-box}
body{margin:0;width:340px;background:var(--bg);color:var(--text);font:14px/1.45 system-ui,-apple-system,Segoe UI,Roboto,sans-serif}
.wrap{padding:16px}
h1{font-size:16px;margin:0 0 12px}
#loading{color:var(--muted);padding:18px 0;text-align:center}
#card{border:1px solid var(--line);border-radius:12px;overflow:hidden;margin-bottom:12px}
#pic{display:block;width:100%;height:170px;object-fit:contain;background:#fff}
.info{padding:10px 12px;border-top:1px solid var(--line)}
#name{font-weight:600;line-height:1.3;max-height:3.9em;overflow:hidden}
#site{color:var(--muted);font-size:12px;margin-top:2px}
#price{color:var(--accent);font-weight:700;font-size:17px;margin-top:6px}
#msg{min-height:1.3em;margin:0 0 10px;font-size:13px;color:var(--muted)}
#msg.err{color:var(--err)}
#msg.ok{color:var(--ok);font-weight:600}
.row{display:flex;gap:8px}
button{flex:1;padding:10px 12px;border-radius:10px;font:inherit;font-weight:600;cursor:pointer;border:1px solid var(--line);background:transparent;color:var(--text)}
button.primary{background:var(--accent);color:var(--accent-text);border-color:var(--accent)}
button:disabled{opacity:.6;cursor:wait}
a{color:var(--accent);font-size:13px;cursor:pointer;display:block;text-align:center;margin-top:10px}
[hidden]{display:none!important}
</style></head><body><div class="wrap">
<h1>Add this to your registry?</h1>
<div id="loading">Looking at this page\u2026</div>
<div id="card" hidden><img id="pic" alt="" hidden><div class="info"><div id="name"></div><div id="site"></div><div id="price" hidden></div></div></div>
<div id="msg" role="status"></div>
<div class="row"><button class="primary" id="add" hidden>Add to registry</button><button id="cancel">Cancel</button></div>
<a id="open" hidden>Open my registry</a>
</div><script src="popup.js"></script></body></html>
"""

EXT_POPUP_JS = r"""(function () {
  var $ = function (id) { return document.getElementById(id); };
  var BASE = '__BASE__';
  var url = null, html = null, image = null;

  function normalize(h) {
    try {
      var u = new URL(h);
      if (u.protocol !== 'http:' && u.protocol !== 'https:') return null;
      u.hash = '';
      if (/PLID\d+/i.test(u.pathname)) u.search = '';
      return u.href;
    } catch (e) { return null; }
  }
  function send(msg) {
    return new Promise(function (resolve) {
      chrome.runtime.sendMessage(msg, function (r) {
        if (chrome.runtime.lastError || !r) resolve({ error: "Can't reach your registry app. Is it running?" });
        else resolve(r);
      });
    });
  }
  function say(text, kind) { $('msg').textContent = text; $('msg').className = kind || ''; }
  function fail(text) {
    $('loading').hidden = true; $('add').hidden = true;
    say(text, 'err'); $('cancel').textContent = 'Close';
  }

  // Runs inside the shop page itself, so it sees exactly what you see.
  __COLLECT__
  function getHtml(tabId) {
    return chrome.scripting.executeScript({ target: { tabId: tabId }, func: collectPage })
      .then(function (res) { return (res && res[0] && res[0].result) || null; })
      .catch(function () { return null; });
  }

  chrome.tabs.query({ active: true, currentWindow: true }, function (tabs) {
    url = normalize(tabs && tabs[0] && tabs[0].url);
    if (!url) { fail('Open a product page on a shop website first, then click the button again.'); return; }
    getHtml(tabs[0].id).then(function (h) {
      html = h;
      return send({ type: 'preview', url: url, html: html });
    }).then(function (r) {
      $('loading').hidden = true;
      if (r.error) { fail(r.error); return; }
      $('card').hidden = false;
      $('name').textContent = r.title || url;
      $('site').textContent = r.site || '';
      if (r.price) { $('price').textContent = r.price; $('price').hidden = false; }
      else say('No price was found. You can set one on your registry page after adding.');
      image = r.image || null;
      if (r.image) { $('pic').src = r.image; $('pic').hidden = false; }
      if (r.exists) { say('This item is already on your registry.', 'ok'); $('cancel').textContent = 'Close'; }
      else $('add').hidden = false;
    });
  });

  $('add').addEventListener('click', function () {
    $('add').disabled = true; $('add').textContent = 'Adding\u2026'; say('');
    send({ type: 'add', url: url, html: html || undefined, image_data: image || undefined }).then(function (r) {
      if (r.error) {
        $('add').disabled = false; $('add').textContent = 'Add to registry'; say(r.error, 'err');
      } else {
        $('add').hidden = true; say('Added to your registry \u2713', 'ok');
        $('cancel').textContent = 'Done'; $('open').hidden = false;
      }
    });
  });
  $('cancel').addEventListener('click', function () { window.close(); });
  $('open').addEventListener('click', function () { chrome.tabs.create({ url: BASE + '/admin' }); });
})();
"""

EXT_README = """Add to Wedding Registry (browser extension)

1. Keep this folder. Do not delete it.
2. In Chrome or Edge, open  chrome://extensions  (Edge: edge://extensions).
3. Turn on Developer mode.
4. Press Load unpacked and choose this folder.

The extension can also add the Add to registry bookmark to your bookmarks bar for you
(button in the app's Add many box), which is why it asks for the bookmarks permission.

Then open any shop website while the wedding registry app is running. Click the extension's
icon (pin it from the puzzle-piece menu) on a product page and a small window asks whether to
add it. You will also see an Add to registry button at the bottom right, and a + Registry
button over products when you hover them. When you click one of those buttons the extension reads the product page and picture in your
browser and sends just the product details to your registry app (shops block the app's server, but never you). The code is in background.js and content.js if you want to read it.

This copy is linked to your account. Do not share it. If you ever need to cut it off, change
your password with the reset command and download a new copy.
"""


EXT_COLLECT = r'''function collectPage() {
  try {
    var head = document.head ? document.head.outerHTML.slice(0, 400000) : '';
    var esc = function (s) {
      return String(s).replace(/&/g, '&amp;').replace(/"/g, '&quot;').replace(/</g, '&lt;');
    };
    var cleanText = function (s) {
      return String(s || '').replace(/\s+/g, ' ').trim();
    };

    var staleSpa = false;
    try {
      var ogUrlEl = document.querySelector('meta[property="og:url"], link[rel="canonical"]');
      var ogUrl = ogUrlEl ? (ogUrlEl.getAttribute('content') || ogUrlEl.getAttribute('href') || '') : '';
      if (ogUrl) {
        var u1 = new URL(ogUrl, location.href);
        var p1 = u1.pathname.replace(/\/+$/, '');
        var p2 = location.pathname.replace(/\/+$/, '');
        if (p1 && p2 && p1 !== p2 && p2.indexOf(p1) < 0 && p1.indexOf(p2) < 0) staleSpa = true;
      }
    } catch (e) {}

    var h1 = document.querySelector('main h1, [role="main"] h1, h1');
    var pageTitle = cleanText(h1 ? h1.textContent : '') || cleanText(document.title);
    if (pageTitle.length > 260) pageTitle = pageTitle.slice(0, 260);

    var pic = '', dbg = '';
    try {
      var bestA = 0, k, el, rc, src, area, nat, big = 0, list, bg, m2, w, h, ratio;
      var pickSrcset = function (ss) {
        if (!ss) return '';
        var parts = ss.split(','), bestU = '', bestW = -1, j, seg, mW;
        for (j = 0; j < parts.length; j++) {
          seg = parts[j].trim().split(/\s+/);
          if (!seg[0]) continue;
          mW = seg[1] ? parseFloat(seg[1]) : 1;
          if (isNaN(mW)) mW = 1;
          if (mW >= bestW) { bestW = mW; bestU = seg[0]; }
        }
        return bestU;
      };
      var imgSrc = function (im) {
        var s = im.currentSrc || im.getAttribute('src') || im.getAttribute('data-src') ||
                im.getAttribute('data-original') || im.getAttribute('data-lazy-src') ||
                im.getAttribute('data-zoom-image') || im.getAttribute('data-large_image') ||
                im.getAttribute('data-full-src') || im.getAttribute('data-image') || '';
        if (!s || s.indexOf('data:') === 0) {
          s = pickSrcset(im.getAttribute('srcset') || im.getAttribute('data-srcset'));
        }
        if ((!s || s.indexOf('data:') === 0) && im.parentElement && im.parentElement.tagName === 'PICTURE') {
          var srcs = im.parentElement.querySelectorAll('source');
          for (var p = 0; p < srcs.length; p++) {
            s = pickSrcset(srcs[p].getAttribute('srcset') || srcs[p].getAttribute('data-srcset'));
            if (s && s.indexOf('data:') !== 0) break;
          }
        }
        return s;
      };
      var imgs = document.images;
      for (k = 0; k < imgs.length; k++) {
        el = imgs[k]; rc = el.getBoundingClientRect();
        src = imgSrc(el);
        if (!src || src.indexOf('data:') === 0) continue;
        try { src = new URL(src, location.href).href; } catch (e) { continue; }
        if (!/^https?:/i.test(src)) continue;
        nat = Math.min(el.naturalWidth || 0, el.naturalHeight || 0);
        w = rc.width || el.naturalWidth || el.width || 0;
        h = rc.height || el.naturalHeight || el.height || 0;
        if (w < 100 || h < 100) continue;
        if (rc.width === 0 && nat < 150) continue;
        big++;
        area = w * h * (nat >= 200 ? 2 : 1) * (rc.width > 0 && rc.top >= 0 && rc.top < window.innerHeight ? 2 : 1);
        if (el.closest && el.closest('header,nav,footer')) area *= 0.01;
        else if (el.closest && el.closest('[class*="related" i],[class*="recommend" i],[class*="similar" i],[class*="also" i],[class*="recently" i],[class*="cart" i]')) area *= 0.05;
        else if (el.closest && el.closest('main,[role="main"],[class*="product" i],[class*="gallery" i],[class*="pdp" i]')) area *= 3;
        ratio = Math.max(w / h, h / w);
        if (ratio > 2.6) area *= 0.1;
        if (/\.svg(\?|$)/i.test(src)) area *= 0.01;
        if (/logo|sprite|icon|avatar|badge|payment|banner|spinner|loader|placeholder/i.test(src)) area *= 0.05;
        if (area > bestA) { bestA = area; pic = src; }
      }
      dbg = 'imgs=' + imgs.length + ' sized=' + big;
      if (!pic) {
        list = document.querySelectorAll('div,figure,a,span,li');
        for (k = 0; k < list.length && k < 2500; k++) {
          el = list[k];
          if (el.closest && el.closest('header,nav,footer')) continue;
          rc = el.getBoundingClientRect();
          if (rc.width < 150 || rc.height < 150 || rc.top > window.innerHeight * 1.5 || rc.bottom < 0) continue;
          bg = getComputedStyle(el).backgroundImage || '';
          m2 = /url\(["']?(https?:[^"')]+)/i.exec(bg);
          if (!m2) continue;
          area = rc.width * rc.height;
          if (/logo|sprite|icon|banner/i.test(m2[1])) area *= 0.05;
          if (area > bestA) { bestA = area; pic = m2[1]; }
        }
        dbg += ' bg=' + (pic ? 'yes' : 'no');
      }
    } catch (e) { dbg += ' err'; }

    var priceStr = '', curStr = '';
    try {
      var badWrap = function (el) {
        if (!el || !el.closest) return false;
        return !!el.closest('header,nav,footer,del,s,strike,[class*="related" i],[class*="recommend" i],[class*="similar" i],[class*="upsell" i],[class*="cross" i],[class*="recently" i],[class*="mini-cart" i],[class*="minicart" i],[class*="old-price" i],[class*="old_price" i],[class*="oldPrice" i],[class*="was-price" i],[class*="wasPrice" i],[class*="compare" i],[class*="strike" i],[class*="list-price" i],[class*="listPrice" i],[data-price-type="oldPrice"]');
      };
      var isStruck = function (el) {
        if (badWrap(el)) return true;
        try {
          var cs = getComputedStyle(el);
          if (cs.display === 'none' || cs.visibility === 'hidden') return true;
          if ((cs.textDecorationLine || cs.textDecoration || '').indexOf('line-through') >= 0) return true;
        } catch (e) {}
        return false;
      };
      var badWords = /\b(was|save|off|discount|per\s*month|monthly|installment|credit|layby|delivery|shipping|ebucks|points|earn|minimum)\b|\/\s*mo\b|p\/m\b/i;
      var extractPriceText = function (raw) {
        var t = cleanText(raw);
        if (!t || t.length > 40 || badWords.test(t)) return '';
        var m = t.match(/(?:R|ZAR|US\$|\$|€|£|AUD|CAD|NZD)\s*\d[\d\s,.]*/i) ||
                t.match(/\d[\d\s,.]*\s*(?:ZAR|USD|EUR|GBP)/i);
        return m ? cleanText(m[0]) : '';
      };

      var ipEls = document.querySelectorAll('[itemprop="price"]');
      for (k = 0; k < ipEls.length; k++) {
        el = ipEls[k];
        if (el.tagName === 'META' || badWrap(el)) continue;
        var val = cleanText(el.getAttribute('content') || el.getAttribute('value') || el.textContent);
        if (val && /\d/.test(val) && val.length <= 35) {
          priceStr = val;
          var scope = el.closest('[itemscope]') || document;
          var curEl = scope.querySelector('[itemprop="priceCurrency"]');
          if (curEl) curStr = cleanText(curEl.getAttribute('content') || curEl.textContent);
          break;
        }
      }

      if (/(^|\.)amazon\./i.test(location.hostname)) {
        var boxes = ['#corePriceDisplay_desktop_feature_div', '#corePriceDisplay_mobile_feature_div',
          '#corePrice_feature_div', '#corePrice_desktop', '#apex_desktop'];
        var found = '';
        for (var b = 0; b < boxes.length && !found; b++) {
          var ap = document.querySelectorAll(boxes[b] + ' .a-price:not([data-a-strike="true"])');
          for (var a = 0; a < ap.length && !found; a++) {
            var off = ap[a].querySelector('.a-offscreen');
            var whole = ap[a].querySelector('.a-price-whole');
            var offText = cleanText(off ? off.textContent : '');
            if (/\d/.test(offText)) found = offText;
            else if (whole) {
              var sym = ap[a].querySelector('.a-price-symbol');
              var frac = ap[a].querySelector('.a-price-fraction');
              found = cleanText(sym ? sym.textContent : '') + whole.textContent.replace(/\D/g, '') +
                      '.' + (frac ? frac.textContent.replace(/\D/g, '') : '00');
            }
          }
        }
        if (found) { priceStr = found; curStr = ''; }
      }

      if (!priceStr) {
        var sels = [
          '.a-price:not([data-a-strike="true"]) .a-offscreen',
          '#corePriceDisplay_desktop_feature_div .a-offscreen',
          '#priceblock_ourprice', '#priceblock_dealprice',
          '[data-ref="buybox-price"]',
          '[data-testid*="product-price" i]', '[data-testid*="price" i]', '[data-test*="price" i]',
          '.price--current', '.current-price', '.sale-price', '.special-price .price',
          '.price-item--sale', '.price-item--regular', '.product__price .money',
          '.product-single__price', '.woocommerce-Price-amount',
          '[class*="buybox" i] [class*="price" i]', '[class*="pdp" i] [class*="price" i]',
          '[class*="product-price" i]', '[class*="productPrice" i]', '[class*="ProductPrice" i]',
          '[data-price-amount]', '[data-product-price]'
        ];
        var bestScore = -1;
        var candEls = document.querySelectorAll(sels.join(','));
        for (k = 0; k < candEls.length && k < 200; k++) {
          el = candEls[k];
          if (isStruck(el)) continue;
          rc = el.getBoundingClientRect();
          if (rc.width === 0 && rc.height === 0 && !(el.classList && el.classList.contains('a-offscreen'))) continue;
          var pTxt = extractPriceText(el.textContent);
          if (!pTxt) {
            var attrP = cleanText(el.getAttribute('data-price-amount') || el.getAttribute('data-product-price') || '');
            if (attrP && /^\d[\d.,]*$/.test(attrP)) pTxt = attrP;
          }
          if (!pTxt) continue;
          var fs = 14;
          try { fs = parseFloat(getComputedStyle(el).fontSize) || 14; } catch (e) {}
          var sc = fs;
          if (el.closest && el.closest('main,[role="main"],#main,[class*="buybox" i],[class*="summary" i],[class*="product-info" i]')) sc += 25;
          if (rc.top >= 0 && rc.top < window.innerHeight * 1.2) sc += 20;
          if (rc.top > window.innerHeight * 1.6) sc -= 15;
          if (el.closest && el.closest('[class*="card" i],[class*="tile" i],[class*="carousel" i]')) sc -= 20;
          if (sc > bestScore) { bestScore = sc; priceStr = pTxt; }
        }
      }

      if (!priceStr) {
        var rootEl = document.querySelector('main, [role="main"], #main') || document.body;
        if (rootEl) {
          var allEls = rootEl.querySelectorAll('[class*="price" i], [id*="price" i], span, div, p, b, strong');
          var bestG = -1;
          for (k = 0; k < allEls.length && k < 1200; k++) {
            el = allEls[k];
            if (el.children.length > 3 || isStruck(el)) continue;
            rc = el.getBoundingClientRect();
            if (rc.width <= 0 || rc.height <= 0 || rc.top < 0 || rc.top > window.innerHeight * 1.25) continue;
            var tx = cleanText(el.textContent);
            if (!tx || tx.length > 30 || badWords.test(tx)) continue;
            var gm = tx.match(/^((?:R|ZAR|US\$|\$|€|£|AUD|CAD|NZD)\s*\d[\d\s,.]*|\d[\d\s,.]*\s*(?:ZAR|USD|EUR|GBP))$/i);
            if (!gm) continue;
            var gfs = 14;
            try { gfs = parseFloat(getComputedStyle(el).fontSize) || 14; } catch (e) {}
            var gsc = gfs + (rc.top < window.innerHeight * 0.85 ? 15 : 0);
            if (el.closest && el.closest('[class*="card" i],[class*="tile" i]')) gsc -= 20;
            if (gsc > bestG) { bestG = gsc; priceStr = cleanText(gm[1]); }
          }
        }
      }
    } catch (e) {}

    var tags = (staleSpa ? '<meta name="wr:spa" content="1">' : '') +
               (pageTitle ? '<meta property="wr:title" content="' + esc(pageTitle) + '">' : '') +
               (pic ? '<meta property="wr:image" content="' + esc(pic) + '">' : '') +
               (priceStr ? '<meta property="wr:price" content="' + esc(priceStr) + '">' : '') +
               (curStr ? '<meta property="wr:currency" content="' + esc(curStr) + '">' : '') +
               '<meta name="wr:debug" content="' + esc(dbg) + '">';

    var extra = '', n = 0;
    document.querySelectorAll('script[type="application/ld+json"]').forEach(function (sc) {
      if (n > 300000 || (sc.closest && sc.closest('head'))) return;
      var t = (sc.textContent || '').slice(0, 150000); n += t.length;
      extra += '<script type="application/ld+json">' + t + '</script>';
    });
    if (/(^|\.)amazon\./i.test(location.hostname)) {
      return '<html>' + tags + document.documentElement.innerHTML.slice(0, 2500000) + '</html>';
    }
    return '<html>' + tags + head + '<body>' + extra + '</body></html>';
  } catch (e) { return null; }
}'''


def build_extension_zip(token=""):
    buf = io.BytesIO()
    files = {
        "manifest.json": EXT_MANIFEST,
        "background.js": EXT_BACKGROUND,
        "content.js": EXT_CONTENT,
        "popup.html": EXT_POPUP_HTML,
        "popup.js": EXT_POPUP_JS,
        "README.txt": EXT_README,
    }
    with zipfile.ZipFile(buf, "w", zipfile.ZIP_DEFLATED) as z:
        for name, text in files.items():
            text = (text.replace("__COLLECT__", EXT_COLLECT).replace("__BOOKMARKLET__", json.dumps(BOOKMARKLET)).replace("__BASE__", BASE_URL)
                    .replace("__TOKEN__", token).replace("__PORT__", str(PORT)))
            z.writestr("wedding-registry-extension/" + name, text)
    return buf.getvalue()


SECURITY_HEADERS = {
    "Content-Security-Policy": (
        "default-src 'self'; img-src 'self' data: https://www.google.com https://*.gstatic.com; style-src 'self' 'unsafe-inline'; "
        "script-src 'self' 'unsafe-inline'; frame-ancestors 'none'; form-action 'self'; base-uri 'none'"
    ),
    "X-Content-Type-Options": "nosniff",
    "Referrer-Policy": "no-referrer",
    "X-Frame-Options": "DENY",
}
if PUBLIC_URL.startswith("https"):
    SECURITY_HEADERS["Strict-Transport-Security"] = "max-age=31536000"


class Handler(BaseHTTPRequestHandler):
    def log_message(self, *args):
        pass  # never log request details

    def _send(self, code, ctype, body, extra=None):
        self.send_response(code)
        self.send_header("Content-Type", ctype)
        self.send_header("Content-Length", str(len(body)))
        self.send_header("Cache-Control", "no-store")
        for k, v in SECURITY_HEADERS.items():
            self.send_header(k, v)
        for k, v in (extra or {}).items():
            self.send_header(k, v)
        self.end_headers()
        self.wfile.write(body)

    def _json(self, obj, code=200, extra=None):
        self._send(code, "application/json", json.dumps(obj).encode(), extra)

    def _html(self, page, code=200):
        self._send(code, "text/html; charset=utf-8", page.encode(), None)

    def _redirect(self, to):
        self.send_response(302)
        self.send_header("Location", to)
        self.send_header("Cache-Control", "no-store")
        self.end_headers()

    def _ip(self):
        if PUBLIC_URL:  # running behind your own reverse proxy: it adds the visitor's address
            fwd = self.headers.get("X-Forwarded-For", "")
            if fwd:
                return fwd.split(",")[0].strip()[:64]
        return self.client_address[0]

    def _sid(self):
        jar = SimpleCookie()
        try:
            jar.load(self.headers.get("Cookie", ""))
        except Exception:
            return None
        m = jar.get("wr_sid")
        return m.value if m else None

    def _auth(self):
        """The signed-in account for this request (login cookie, or the extension's token)."""
        bearer = self.headers.get("Authorization", "")
        if bearer.startswith("Bearer "):
            return user_by_token(bearer[7:].strip())
        sid = self._sid()
        return user_by_session(sid) if sid else None

    def _cookie(self, sid, max_age):
        flags = f"Path=/; HttpOnly; SameSite=Lax; Max-Age={max_age}"
        if PUBLIC_URL.startswith("https"):
            flags += "; Secure"
        return {"Set-Cookie": f"wr_sid={sid}; {flags}"}

    def do_GET(self):
        parsed = urllib.parse.urlparse(self.path)
        path = parsed.path
        qs = urllib.parse.parse_qs(parsed.query)

        # public pages
        if path == "/":
            return self._html(LANDING_PAGE)
        if path in ("/login", "/signup"):
            if self._auth():
                return self._redirect("/admin")
            return self._html(AUTH_PAGE)
        if path == "/registry":
            return self._redirect("/")
        if path.startswith("/r/"):
            slug = urllib.parse.unquote(path[3:]).strip("/")
            if guest_view(slug) is None:
                return self._html(NOTFOUND_PAGE, 404)
            return self._html(GUEST_PAGE)
        if path == "/favicon.ico":
            return self._send(204, "image/x-icon", b"")

        # public data
        if path == "/api/me":
            ctx = self._auth()
            return self._json({"email": ctx["email"] if ctx else None})
        if path == "/api/find":
            return self._json(find_registries((qs.get("q") or [""])[0][:80], self._ip()))
        if path == "/api/cron/prices":
            key = (qs.get("key") or [""])[0]
            if not CRON_KEY or not hmac.compare_digest(key.encode(), CRON_KEY.encode()):
                return self._json({"error": "Not found."}, 404)
            threading.Thread(target=refresh_all_prices, daemon=True).start()
            return self._json({"ok": True})
        if path == "/api/guest/delivery":
            return self._json(guest_delivery((qs.get("slug") or [""])[0], self._ip()))
        if path == "/api/guest/registry":
            view = guest_view((qs.get("slug") or [""])[0])
            if view is None:
                return self._json({"error": "Registry not found."}, 404)
            return self._json(view)
        if path.startswith("/img/"):
            item_id = path[5:]
            with LOCK:
                regs = load_data()["registries"]
            for r in regs:
                if not r.get("owner"):
                    continue
                for it in r["items"]:
                    if it["id"] == item_id and it.get("image"):
                        name = Path(it["image"]).name
                        blob = image_load(name)
                        if blob is not None:
                            return self._send(
                                200, TYPE_BY_EXT.get(Path(name).suffix.lower(), "image/jpeg"),
                                blob, {"Cache-Control": "private, max-age=86400"},
                            )
                        break
            return self._send(404, "text/plain", b"not found")

        # signed-in pages
        if path == "/admin":
            if not self._auth():
                return self._redirect("/login")
            return self._html(ADMIN_PAGE)
        if path in ("/api/admin", "/api/ping", "/orders.csv", "/extension.zip"):
            ctx = self._auth()
            if not ctx:
                return self._json({"error": "Please log in."}, 401)
            if path == "/api/ping":
                return self._json({"ok": True})
            if path == "/api/admin":
                return self._json(admin_view(ctx))
            if path == "/extension.zip":
                return self._send(
                    200, "application/zip", build_extension_zip(user_token(ctx["uid"])),
                    {"Content-Disposition": 'attachment; filename="registry-extension.zip"'},
                )
            return self._send(
                200, "text/csv; charset=utf-8", orders_csv(ctx["rid"]).encode("utf-8-sig"),
                {"Content-Disposition": 'attachment; filename="registry-orders.csv"'},
            )
        self._html(NOTFOUND_PAGE, 404)

    def do_POST(self):
        if self.headers.get("X-Registry") != "1":
            return self._send(403, "text/plain", b"forbidden")
        length = int(self.headers.get("Content-Length") or 0)
        # Only a logged-in extension/page may send the big payloads (page head + product picture).
        path0 = urllib.parse.urlparse(self.path).path
        limit = 12_000_000 if path0 in ("/api/add", "/api/preview") and self._auth() else 100_000
        if length > limit:
            return self._send(413, "text/plain", b"too large")
        try:
            data = json.loads(self.rfile.read(length) or b"{}")
            if not isinstance(data, dict):
                raise ValueError
        except ValueError:
            return self._json({"error": "Bad request."}, 400)
        path = urllib.parse.urlparse(self.path).path

        if path in ("/api/signup", "/api/login"):
            res = (signup if path == "/api/signup" else login)(data, self._ip())
            sid = res.pop("_sid", None)
            return self._json(res, 200, self._cookie(sid, SESSION_DAYS * 86400) if sid else None)
        if path == "/api/logout":
            sid = self._sid()
            if sid:
                logout(sid)
            return self._json({"ok": True}, 200, self._cookie("", 0))
        if path in ("/api/guest/hold", "/api/guest/release", "/api/guest/bought"):
            return self._json(guest_gift(path.rsplit("/", 1)[1], data, self._ip()))
        if path == "/api/guest/checkout":
            return self._json(verify_prices(data, self._ip()) or checkout(data, self._ip()))

        ctx = self._auth()
        if not ctx:
            return self._json({"error": "Please log in again."}, 401)
        rid = ctx["rid"]
        if path == "/api/add":
            ph, img = data.get("html"), data.get("image_data")
            self._json(add_item(rid, str(data.get("url", "")),
                                ph if isinstance(ph, str) else None,
                                img if isinstance(img, str) else None, data.get("qty", 1)))
        elif path == "/api/preview":
            ph = data.get("html")
            self._json(preview_only(rid, str(data.get("url", "")), ph if isinstance(ph, str) else None))
        elif path == "/api/update":
            self._json(update_item(rid, str(data.get("id", "")), data))
        elif path == "/api/remove":
            self._json(remove_item(rid, str(data.get("id", ""))))
        elif path == "/api/settings":
            self._json(update_settings(rid, data))
        else:
            self._json({"error": "Not found."}, 404)


def main():
    if "--reset-password" in sys.argv:
        i = sys.argv.index("--reset-password")
        email = sys.argv[i + 1] if i + 1 < len(sys.argv) else ""
        temp = reset_password(email)
        if temp:
            print(f"Temporary password for {email}:  {temp}")
            print("Log in with it, and it works until the account is reset again. All other logins were signed out.")
        else:
            print(f"No account found for '{email}'.")
        return
    if "--migrate-to-db" in sys.argv:
        migrate_to_db()
        return
    try:
        init_storage()
        sync_purchase_log()
    except Exception as e:
        print(f"Could not connect to the database: {type(e).__name__}: {e}")
        print("Check DATABASE_URL. Nothing has been started.")
        return
    try:
        server = ThreadingHTTPServer((BIND, PORT), Handler)
    except OSError:
        print(f"Port {PORT} is already in use. Close the other copy and try again.")
        return
    print(f"{BRAND} wedding registry is running (TEST MODE: no real payments are taken).")
    print(f"  Home page       : {BASE_URL}")
    print(f"  Couples log in  : {BASE_URL}/login")
    if SHARE and not PUBLIC_URL:
        print(f"  On your Wi-Fi   : http://{lan_ip()}:{PORT}   (guests open registries from here)")
    elif not SHARE and not PUBLIC_URL:
        print("  To let phones on your Wi-Fi open it, restart with:  python wedding_registry.py --share")
    if USE_DB:
        print("  Data saved in   : PostgreSQL database (DATABASE_URL)  (contains accounts: keep it private)")
    else:
        print(f"  Data saved in   : {DATA_FILE}  (contains accounts: keep it private and back it up)")
    print("  Forgot a password?  python wedding_registry.py --reset-password someone@example.com")
    print("Press Ctrl+C to stop.")
    threading.Thread(target=price_loop, daemon=True).start()
    if not PUBLIC_URL:
        threading.Timer(0.6, lambda: webbrowser.open(BASE_URL)).start()
    try:
        server.serve_forever()
    except KeyboardInterrupt:
        print("\nStopped.")


if __name__ == "__main__":
    main()
