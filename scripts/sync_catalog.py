#!/usr/bin/env python3
"""
Builds and enriches the public Meta Quest VR catalog JSON (`catalog_2420.json`)
from public HTTP 200 endpoints, BitTorrent swarm ut_metadata, OculusDB store dump,
Steam Store Russian metadata/screenshots, SideQuest API, and mirrors covers
into `covers/<id>.jpg` for fast HTTP 200 delivery without Cloudflare.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
import html
import io
import json
import os
import re
import sys
import tempfile
import threading
import time
import urllib.error
import urllib.parse
import urllib.request
import xml.etree.ElementTree as ET
from pathlib import Path
from typing import Any

PVC_URL = os.environ.get("CATALOG_PVC_URL", "https://api.rutracker.cc/v1/static/pvc/f/2420")
ATOM_URL = os.environ.get("CATALOG_ATOM_URL", "https://feed.rutracker.cc/atom/f/2420.atom")
OCULUSDB_ALLAPPS_URL = "https://oculusdb.rui2015.me/api/v1/allapps"
RAW_COVERS_BASE = "https://raw.githubusercontent.com/Silentam/Quest-VR-Catalog/main/covers"

MAX_LOOKUP_CANDIDATES = int(os.environ.get("CATALOG_MAX_LOOKUPS", "1700"))
METADATA_BUDGET_SECONDS = int(os.environ.get("CATALOG_METADATA_BUDGET_SEC", "180"))
SLIDING_WINDOW_SIZE = 180
PER_TORRENT_TIMEOUT_SEC = 25

PUBLIC_TRACKERS = [
    "udp://tracker.opentrackr.org:1337/announce",
    "udp://open.stealth.si:80/announce",
    "udp://exodus.desync.com:6969/announce",
    "udp://tracker.torrent.eu.org:451/announce",
    "http://retracker.local/announce",
]

SWARM_RESOLVE_TRACKERS = [
    "http://bt.t-ru.org/ann?magnet",
    "http://bt2.t-ru.org/ann?magnet",
    "http://bt3.t-ru.org/ann?magnet",
    "http://bt4.t-ru.org/ann?magnet",
] + PUBLIC_TRACKERS[:4]

PACKAGE_COMPONENT_RE = re.compile(
    r"^(?:com|org|net|io|de|jp|ru|uk|fr|cn|xyz|games|vr|oculus|unity|unreal|alvr|icosa)\.[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+$"
)
OBB_FILE_RE = re.compile(r"^(?:main|patch)\.\d+\.([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+)\.obb$", re.IGNORECASE)
VERSION_TOKEN_RE = re.compile(r"(?:^|[\s_\[\(])v(\d+(?:\.\d+){0,3}[A-Za-z]?)(?:$|[\s_\]\)])", re.IGNORECASE)
HEX40_RE = re.compile(r"^[0-9a-fA-F]{40}$")
MAGNET_HASH_RE = re.compile(r"urn:btih:([0-9a-fA-F]{40})")
TOPIC_ID_RE = re.compile(r"(?:/t/|viewtopic\.php\?t=)(\d+)")

STOPWORDS = {"vr", "the", "a", "an", "of", "for", "and", "in", "to", "edition", "meta", "quest", "oculus"}

KNOWN_PACKAGE_OVERRIDES: dict[str, tuple[str, str]] = {
    "com.anagan.qgo": ("Quest Games Optimizer", "Утилиты VR"),
    "cn.vr4p.oculus4xvrplayerov": ("4XVR Video Player", "Утилиты VR"),
    "xyz.skybox.player.ovr": ("SKYBOX VR Video Player", "Утилиты VR"),
    "alvr.client.stable": ("ALVR Client XR", "Утилиты VR"),
    "icosa.openbrush": ("Open Brush VR", "Творчество"),
    "com.drbeef.questzdoom": ("QuestZDoom VR", "Шутер"),
    "org.citra.emu": ("CitraVR", "Симулятор"),
}

OCULUS_GENRE_MAP: list[tuple[str, list[str]]] = [
    ("Шутер", ["shooter", "fps", "gun"]),
    ("Ритм", ["music", "rhythm", "dance"]),
    ("Спорт", ["sport", "fitness", "boxing", "tennis", "golf"]),
    ("Хоррор", ["horror", "scary", "survival"]),
    ("Головоломка", ["puzzle", "escape"]),
    ("Симулятор", ["simulation", "sim", "flight", "racing", "vehicle"]),
    ("Приключения", ["adventure", "narrative", "rpg", "exploration", "story"]),
    ("Творчество", ["art", "creativity", "design", "education"]),
    ("Утилиты VR", ["utility", "utilities", "media", "video", "productivity", "social", "entertainment"]),
    ("Экшен", ["action", "arcade", "fighting", "sandbox", "casual", "strategy"]),
]


def http_get_bytes(url: str, timeout: int = 25) -> bytes:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
            "Accept": "application/json, application/atom+xml, application/xml, text/xml, image/*, */*",
        },
    )
    with urllib.request.urlopen(req, timeout=timeout) as resp:
        if resp.status < 200 or resp.status >= 300:
            raise RuntimeError(f"HTTP {resp.status} for {url}")
        return resp.read()


def format_size_human(num_bytes: int) -> str:
    if num_bytes <= 0:
        return ""
    units = ["B", "KB", "MB", "GB", "TB"]
    val = float(num_bytes)
    idx = 0
    while val >= 1024.0 and idx < len(units) - 1:
        val /= 1024.0
        idx += 1
    if idx <= 1:
        return f"{int(round(val))} {units[idx]}"
    return f"{val:.2f} {units[idx]}"


def iso_date_from_unix(ts: int) -> str:
    if ts <= 0:
        return ""
    now_ts = int(time.time()) + 86400
    clamped = min(ts, now_ts)
    return dt.datetime.fromtimestamp(clamped, tz=dt.timezone.utc).strftime("%Y-%m-%d")


def infer_category(text: str) -> str:
    low = text.lower()
    mapping = [
        ("Шутер", ["шутер", "shooter", "fps", "doom", "zdoom", "pavlov", "contractors", "breachers", "tactical", "sniper", "arizona", "resident", "pistol whip", "superhot", "zero caliber", "onward", "ghosts of tabor"]),
        ("Ритм", ["ритм", "rhythm", "beat saber", "synth riders", "music", "dance", "unplugged", "ragnarock", "samba"]),
        ("Спорт", ["спорт", "sport", "tennis", "golf", "boxing", "fitness", "eleven", "thrill", "climb", "kayak", "walkabout", "golf+"]),
        ("Хоррор", ["хоррор", "horror", "zombie", "walking dead", "phasmo", "fnaf", "exorcist", "propagation"]),
        ("Симулятор", ["симулятор", "sim", "flight", "racing", "craft", "cooking", "farm", "pcvr", "emu", "citra", "jobsimulator", "job simulator", "vacation simulator", "green hell"]),
        ("Головоломка", ["головолом", "puzzle", "tetris", "room", "moss", "myst", "red matter", "bricktales", "cubism", "i expect you to die"]),
        ("Приключения", ["приключ", "adventure", "rpg", "quest", "story", "assassin", "batman", "metro", "asgard", "wrath", "behemoth", "wanderer", "hubris"]),
        ("Творчество", ["творчеств", "рисован", "paint", "sculpt", "brush", "gravity sketch", "vermilion", "open brush"]),
        ("Утилиты VR", ["утилит", "alvr", "virtual desktop", "player", "skybox", "4xvr", "moon", "launcher", "streaming", "optimizer", "qgo", "immersive"]),
        ("Экшен", ["экшен", "action", "bonelab", "blade", "sorcery", "arcade", "аркад", "sandbox", "песочниц", "battleglide", "underdogs"]),
    ]
    for cat, keywords in mapping:
        if any(k in low for k in keywords):
            return cat
    return "VR-игры"


def map_oculus_genres(genre_names: list[str] | None, fallback_title: str) -> str:
    if genre_names:
        joined = " ".join(str(g).lower() for g in genre_names)
        for cat, kws in OCULUS_GENRE_MAP:
            if any(k in joined for k in kws):
                return cat
    return infer_category(fallback_title)


def clean_bracket_title(raw_title: str) -> tuple[str, list[str], str, str]:
    brackets = re.findall(r"\[([^\]]+)\]", raw_title)
    cleaned = re.sub(r"\[[^\]]*\]", " ", raw_title)
    cleaned = re.sub(r"\s{2,}", " ", cleaned).strip(" -|•")
    if not cleaned:
        cleaned = raw_title.strip()

    tags: list[str] = []
    version = ""
    for b in brackets:
        b_clean = b.strip()
        if not b_clean or b_clean.lower() in {"обновлено", "new", "upd"}:
            continue
        if re.match(r"^\d+(?:[.,]\d+)?\s*(?:gb|mb|гб|мб)$", b_clean, re.IGNORECASE):
            continue
        for part in re.split(r"[,/]", b_clean):
            p = part.strip()
            if p and len(p) <= 28 and p not in tags:
                tags.append(p)

    ver_match = VERSION_TOKEN_RE.search(cleaned) or re.search(r"\b(\d+\.\d+(?:\.\d+)+)\b", cleaned)
    if ver_match:
        version = ver_match.group(1)

    category = infer_category(raw_title)
    return cleaned, tags[:6], version, category


def build_magnet_uri(info_hash_hex: str, title: str) -> str:
    h = info_hash_hex.upper()
    params = [("xt", f"urn:btih:{h}")]
    if title:
        params.append(("dn", title))
    for tr in PUBLIC_TRACKERS:
        params.append(("tr", tr))
    encoded = "&".join(
        f"{k}={urllib.parse.quote(v, safe=':') if k == 'xt' else urllib.parse.quote(v, safe='')}"
        for k, v in params
    )
    return f"magnet:?{encoded}"


def extract_package_and_tags_from_files(file_entries: list[tuple[str, int]]) -> tuple[str, list[str], str]:
    detected_pkg = ""
    has_apk = False
    has_split_apk = False
    has_obb = False
    has_archive = False

    for path_str, _ in file_entries:
        norm = path_str.replace("\\", "/")
        parts = [p for p in norm.split("/") if p]
        fname = parts[-1] if parts else ""
        low_fname = fname.lower()

        if low_fname.endswith(".apk"):
            has_apk = True
            if low_fname.startswith("split_") or low_fname.startswith("config."):
                has_split_apk = True
        elif low_fname.endswith(".obb"):
            has_obb = True
            m = OBB_FILE_RE.match(fname)
            if m and not detected_pkg:
                detected_pkg = m.group(1)
        elif low_fname.endswith(".zip") or low_fname.endswith(".7z"):
            has_archive = True

        if not detected_pkg:
            for seg in parts[:-1]:
                if PACKAGE_COMPONENT_RE.match(seg):
                    detected_pkg = seg
                    break

    tags: list[str] = ["Meta Quest"]
    if has_obb and has_apk:
        tags.append("APK + OBB")
    elif has_obb:
        tags.append("OBB")
    elif has_split_apk:
        tags.append("Split APK")
    elif has_apk:
        tags.append("APK")
    elif has_archive:
        tags.append("Архив APK+OBB")

    sorted_files = sorted(file_entries, key=lambda x: x[1], reverse=True)
    preview_lines = [f"• {p} ({format_size_human(sz)})" for p, sz in sorted_files[:6] if sz > 0]
    desc_parts = []
    if detected_pkg:
        desc_parts.append(f"Пакет Android: {detected_pkg}")
    if preview_lines:
        desc_parts.append("Состав раздачи:\n" + "\n".join(preview_lines))
    return detected_pkg, tags, "\n\n".join(desc_parts)


def extract_file_section(desc: str) -> str:
    idx = desc.find("Состав раздачи:")
    if idx >= 0:
        return desc[idx:].strip()
    return ""


def metadata_record_from_raw(topic_id: str, raw_name: str, file_entries: list[tuple[str, int]]) -> dict[str, Any]:
    pkg, tags, desc = extract_package_and_tags_from_files(file_entries)
    clean_title, extra_tags, version, category = clean_bracket_title(raw_name)
    merged_tags = list(dict.fromkeys(tags + extra_tags))[:6]
    return {
        "topicId": topic_id,
        "title": clean_title or raw_name,
        "packageName": pkg,
        "version": version,
        "category": category,
        "tags": merged_tags,
        "description": desc,
    }


def load_imported_jsonl(path: Path) -> dict[str, dict[str, Any]]:
    imported: dict[str, dict[str, Any]] = {}
    if not path.exists():
        print(f"[sync] Import JSONL not found: {path}")
        return imported
    with path.open("r", encoding="utf-8") as fh:
        for line in fh:
            line = line.strip()
            if not line:
                continue
            try:
                obj = json.loads(line)
                ih = str(obj.get("infoHash", "")).strip().lower()
                tid = str(obj.get("topicId", "")).strip()
                raw_name = str(obj.get("name", "")).strip()
                if not ih or not raw_name:
                    continue
                files_list = [
                    (str(f.get("path", "")), int(f.get("size", 0)))
                    for f in obj.get("files", [])
                    if isinstance(f, dict)
                ]
                imported[ih] = metadata_record_from_raw(tid, raw_name, files_list)
            except Exception:
                continue
    print(f"[sync] Imported {len(imported)} locally resolved torrents from {path.name}.")
    return imported


def parse_atom_feed(xml_bytes: bytes) -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    if not xml_bytes.strip():
        return result

    ns = {"atom": "http://www.w3.org/2005/Atom"}
    root = ET.fromstring(xml_bytes)
    for entry in root.findall("atom:entry", ns):
        title_el = entry.find("atom:title", ns)
        id_el = entry.find("atom:id", ns)
        updated_el = entry.find("atom:updated", ns)

        raw_title = (title_el.text or "").strip() if title_el is not None else ""
        raw_id = (id_el.text or "").strip() if id_el is not None else ""
        updated_raw = (updated_el.text or "").strip() if updated_el is not None else ""

        topic_id = ""
        m_id = TOPIC_ID_RE.search(raw_id)
        if m_id:
            topic_id = m_id.group(1)

        info_hash = ""
        for link in entry.findall("atom:link", ns):
            href = link.attrib.get("href", "")
            if not topic_id:
                m_href = TOPIC_ID_RE.search(href)
                if m_href:
                    topic_id = m_href.group(1)
            m_hash = MAGNET_HASH_RE.search(href)
            if m_hash:
                info_hash = m_hash.group(1).lower()

        if not topic_id or not raw_title:
            continue

        clean_title, tags, version, category = clean_bracket_title(raw_title)
        updated_date = updated_raw[:10] if len(updated_raw) >= 10 else ""
        result[topic_id] = {
            "topicId": topic_id,
            "infoHash": info_hash,
            "title": clean_title,
            "rawTitle": raw_title,
            "category": category,
            "tags": tags,
            "version": version,
            "updatedAt": updated_date,
        }
    return result


def parse_pvc_json(json_bytes: bytes) -> dict[str, dict[str, Any]]:
    data = json.loads(json_bytes.decode("utf-8"))
    raw_result = data.get("result", {})
    out: dict[str, dict[str, Any]] = {}
    if not isinstance(raw_result, dict):
        return out

    for tid, row in raw_result.items():
        if not isinstance(row, list) or len(row) < 8:
            continue
        info_hash = str(row[7] or "").strip().lower()
        if not HEX40_RE.match(info_hash):
            continue
        seeders = int(row[1] or 0)
        reg_time = int(row[2] or 0)
        size_bytes = int(row[3] or 0)
        leechers = int(row[9] or 0) if len(row) > 9 and row[9] is not None else 0
        if size_bytes <= 0:
            continue

        out[str(tid)] = {
            "topicId": str(tid),
            "infoHash": info_hash,
            "seeders": max(0, seeders),
            "leechers": max(0, leechers),
            "sizeBytes": size_bytes,
            "sizeText": format_size_human(size_bytes),
            "regTime": reg_time,
            "updatedAt": iso_date_from_unix(reg_time),
        }
    return out


def resolve_via_libtorrent(candidates: list[dict[str, Any]], budget_seconds: int) -> dict[str, dict[str, Any]]:
    resolved: dict[str, dict[str, Any]] = {}
    if not candidates or budget_seconds <= 0:
        return resolved

    try:
        import libtorrent as lt  # type: ignore
    except Exception as exc:
        print(f"[sync] libtorrent not installed ({exc}); skipping swarm metadata lookup.")
        return resolved

    print(f"[sync] Starting libtorrent metadata resolution for {len(candidates)} hashes (budget={budget_seconds}s)...", flush=True)
    temp_dir = tempfile.mkdtemp(prefix="quest_meta_")

    ses = lt.session(
        {
            "listen_interfaces": "0.0.0.0:6881,[::]:6881",
            "enable_dht": True,
            "enable_lsd": False,
            "enable_upnp": False,
            "enable_natpmp": False,
            "dht_bootstrap_nodes": "router.bittorrent.com:6881,dht.transmissionbt.com:6881,router.utorrent.com:6881,dht.libtorrent.org:25401",
            "active_downloads": 300,
            "active_seeds": 300,
            "active_limit": 600,
            "connections_limit": 1200,
            "connection_speed": 100,
            "announce_to_all_trackers": True,
            "announce_to_all_tiers": True,
        }
    )

    queue = list(candidates)
    active: dict[str, tuple[Any, float, str]] = {}
    started = time.monotonic()
    last_log = started

    def enqueue_next() -> None:
        while queue and len(active) < SLIDING_WINDOW_SIZE:
            item = queue.pop(0)
            ih = item["infoHash"].lower()
            if ih in active or ih in resolved:
                continue
            magnet = f"magnet:?xt=urn:btih:{ih.upper()}" + "".join(
                f"&tr={urllib.parse.quote(tr, safe='')}" for tr in SWARM_RESOLVE_TRACKERS
            )
            atp = lt.parse_magnet_uri(magnet)
            atp.save_path = temp_dir
            atp.flags |= lt.torrent_flags.upload_mode
            atp.flags &= ~lt.torrent_flags.paused
            handle = ses.add_torrent(atp)
            active[ih] = (handle, time.monotonic(), item["topicId"])

    enqueue_next()

    while active and (time.monotonic() - started) < budget_seconds:
        now = time.monotonic()
        if (now - last_log) >= 30.0:
            print(
                f"[sync] Swarm progress: resolved={len(resolved)}, active={len(active)}, "
                f"remaining={len(queue)}, elapsed={now - started:.0f}s",
                flush=True,
            )
            last_log = now
        done_hashes: list[str] = []

        for ih, (handle, added_at, topic_id) in list(active.items()):
            if not handle.is_valid():
                done_hashes.append(ih)
                continue
            st = handle.status()
            if st.has_metadata:
                ti = handle.torrent_file()
                if ti is not None:
                    raw_name = (ti.name() or "").strip()
                    fs = ti.files()
                    files_list = [(fs.file_path(i), fs.file_size(i)) for i in range(min(fs.num_files(), 250))]
                    resolved[ih] = metadata_record_from_raw(topic_id, raw_name, files_list)
                done_hashes.append(ih)
            elif (now - added_at) >= PER_TORRENT_TIMEOUT_SEC:
                done_hashes.append(ih)

        for ih in done_hashes:
            handle, _, _ = active.pop(ih)
            try:
                ses.remove_torrent(handle)
            except Exception:
                pass

        enqueue_next()
        if active:
            time.sleep(0.4)

    for ih, (handle, _, _) in list(active.items()):
        try:
            ses.remove_torrent(handle)
        except Exception:
            pass

    print(f"[sync] Resolved metadata for {len(resolved)} torrents in {time.monotonic() - started:.1f}s.", flush=True)
    return resolved


def strip_release_clutter(raw_title: str) -> str:
    s = raw_title.strip()
    if s.lower().endswith(".apk"):
        stem = s[:-4]
        if "." in stem:
            generic = {
                "com", "org", "net", "xyz", "cn", "io", "de", "uk", "ru", "vr", "ovr",
                "quest", "santacruz", "eureka", "android", "app", "apk", "games",
                "studio", "oculus", "vrloc", "vrp",
            }
            parts = [p for p in stem.split(".") if p and p.lower() not in generic]
            if len(parts) >= 2 and parts[0].lower().endswith("labs"):
                parts = parts[1:]
            s = " ".join(parts[-2:] if len(parts) > 2 else parts) if parts else stem.split(".")[-1]
    s = re.sub(r"-(VRP|VRLOC|NIF|ROOKIE|QUEST|R\d+|v\d+).*$", "", s, flags=re.IGNORECASE)
    s = re.sub(r"\((Inc Lang Packs|with assets|manual install|Quest\d*)\)", " ", s, flags=re.IGNORECASE)
    s = re.sub(r"\+\s*(All DLC|QuestPatcher|with assets).*$", "", s, flags=re.IGNORECASE)
    s = re.sub(r"\bv\.?\s*\d[\w.+_-]*$", "", s, flags=re.IGNORECASE)
    s = re.sub(r"\bRUS\b|\bENG\b", "", s, flags=re.IGNORECASE)
    s = re.sub(r"\s*[-_:]+\s*$", "", s)
    s = re.sub(r"\s{2,}", " ", s).strip()
    if s and s.islower():
        s = s.title()
    return s or raw_title.strip()


def normalize_package_variants(pkg: str) -> list[str]:
    clean = pkg.strip().lower()
    if not clean:
        return []
    variants = [clean]
    for prefix in ("vrloc.", "vrp.", "nif.", "quest."):
        if clean.startswith(prefix):
            variants.append(clean[len(prefix):])
    if clean.endswith(".apk"):
        variants.append(clean[:-4])
    return list(dict.fromkeys(v for v in variants if v))


def normalize_match_key(text: str) -> str:
    cleaned = strip_release_clutter(text).lower()
    cleaned = re.sub(r"[^a-z0-9]+", "", cleaned)
    return cleaned


def tokenize_title(s: str) -> set[str]:
    tokens = set(re.findall(r"[a-z0-9]{2,}", s.lower()))
    return {t for t in tokens if t not in STOPWORDS}


def is_strong_title_match(query_clean: str, candidate_name: str, threshold: float = 0.70) -> bool:
    q_low = query_clean.lower().strip()
    c_low = candidate_name.lower().strip()
    if not q_low or not c_low:
        return False
    if q_low == c_low:
        return True
    q_toks = tokenize_title(q_low)
    c_toks = tokenize_title(c_low)
    if not q_toks or not c_toks:
        return False
    common = q_toks & c_toks
    if not common:
        return False
    if len(q_toks) == 1:
        return q_toks.issubset(c_toks) and len(c_toks) <= 3
    overlap = len(common) / float(len(q_toks))
    return overlap >= threshold


def clean_oculus_description(raw_desc: str) -> str:
    if not raw_desc:
        return ""
    text = html.unescape(raw_desc)
    # Remove OculusDB embedded markdown video/image JSON placeholders like ![{"type":"video"...}](https://...)
    text = re.sub(r"!\[[^\]]*\]\([^)]*\)", "", text)
    text = re.sub(r"\[([^\]]+)\]\((https?://[^)]+)\)", r"\1", text)
    text = text.replace("\r\n", "\n")
    text = re.sub(r"\n{3,}", "\n\n", text)
    return text.strip()


def load_oculusdb_index(cache_file: Path | None = None) -> tuple[dict[str, dict[str, Any]], dict[str, dict[str, Any]]]:
    by_pkg: dict[str, dict[str, Any]] = {}
    by_name: dict[str, dict[str, Any]] = {}
    raw_bytes = b""

    try:
        if cache_file and cache_file.exists() and (time.time() - cache_file.stat().st_mtime) < 12 * 3600:
            raw_bytes = cache_file.read_bytes()
        else:
            print(f"[sync] Downloading Meta Quest Store dump ({OCULUSDB_ALLAPPS_URL})...", flush=True)
            raw_bytes = http_get_bytes(OCULUSDB_ALLAPPS_URL, timeout=90)
            if cache_file:
                cache_file.parent.mkdir(parents=True, exist_ok=True)
                cache_file.write_bytes(raw_bytes)
    except Exception as exc:
        print(f"[sync] Warning fetching OculusDB allapps: {exc}", flush=True)
        if cache_file and cache_file.exists():
            raw_bytes = cache_file.read_bytes()

    if not raw_bytes:
        return by_pkg, by_name

    try:
        apps = json.loads(raw_bytes.decode("utf-8"))
    except Exception as exc:
        print(f"[sync] Warning decoding OculusDB JSON: {exc}", flush=True)
        return by_pkg, by_name

    if not isinstance(apps, list):
        return by_pkg, by_name

    for app in apps:
        if not isinstance(app, dict):
            continue
        display_name = str(app.get("displayName") or app.get("display_name") or app.get("appName") or "").strip()
        if not display_name:
            continue
        pkg = str(app.get("packageName") or "").strip()
        desc = clean_oculus_description(str(app.get("display_long_description") or app.get("display_long_description_unprocessed") or ""))
        img = str(app.get("img") or "").strip()
        genres = [str(x) for x in (app.get("genre_names") or []) if x]
        publisher = str(app.get("publisher_name") or "").strip()
        hmds = [str(x).upper() for x in (app.get("supported_hmd_platforms") or []) if x]

        record = {
            "id": str(app.get("id") or ""),
            "title": display_name,
            "packageName": pkg,
            "description": desc,
            "img": img,
            "genres": genres,
            "publisher": publisher,
            "hmds": hmds,
        }

        if pkg:
            low_pkg = pkg.lower()
            existing = by_pkg.get(low_pkg)
            if existing is None or (not existing["img"] and img) or (len(desc) > len(existing["description"])):
                by_pkg[low_pkg] = record

        key = normalize_match_key(display_name)
        if len(key) >= 4:
            existing_n = by_name.get(key)
            if existing_n is None or (not existing_n["img"] and img) or (not existing_n["packageName"] and pkg):
                by_name[key] = record

    print(f"[sync] Indexed OculusDB: {len(by_pkg)} packages, {len(by_name)} named titles.", flush=True)
    return by_pkg, by_name


def lookup_steam_full(query_clean: str) -> tuple[dict[str, Any] | None, bool]:
    """Returns (steam_metadata, rate_limited)."""
    search_url = "https://store.steampowered.com/api/storesearch/?term=" + urllib.parse.quote(query_clean) + "&l=english&cc=US"
    try:
        search_data = json.loads(http_get_bytes(search_url, timeout=8).decode("utf-8"))
        matched_appid = None
        for item in search_data.get("items", [])[:4]:
            name = str(item.get("name", ""))
            appid = item.get("id")
            if appid and is_strong_title_match(query_clean, name, threshold=0.70):
                matched_appid = int(appid)
                break
        if not matched_appid:
            return None, False

        details_url = f"https://store.steampowered.com/api/appdetails?appids={matched_appid}&l=russian"
        details_raw = json.loads(http_get_bytes(details_url, timeout=8).decode("utf-8"))
        entry = details_raw.get(str(matched_appid), {})
        if not entry.get("success"):
            return {
                "appid": matched_appid,
                "coverUrl": f"https://shared.fastly.steamstatic.com/store_item_assets/steam/apps/{matched_appid}/header.jpg",
                "shortDesc": "",
                "screenshots": [],
                "genres": [],
            }, False

        data = entry.get("data", {})
        short_desc = html.unescape(re.sub(r"<[^>]+>", " ", str(data.get("short_description") or ""))).strip()
        short_desc = re.sub(r"\s{2,}", " ", short_desc)
        shots = []
        for s in (data.get("screenshots") or [])[:4]:
            u = str(s.get("path_thumbnail") or s.get("path_full") or "").strip()
            if u.startswith("https://"):
                u = u.replace("https://shared.akamai.steamstatic.com/", "https://shared.fastly.steamstatic.com/")
                shots.append(u)
        genres = [str(g.get("description")) for g in (data.get("genres") or []) if g.get("description")]
        return {
            "appid": matched_appid,
            "name": str(data.get("name") or "").strip(),
            "coverUrl": f"https://shared.fastly.steamstatic.com/store_item_assets/steam/apps/{matched_appid}/header.jpg",
            "shortDesc": short_desc,
            "screenshots": shots,
            "genres": genres,
        }, False
    except urllib.error.HTTPError as e:
        if e.code == 429:
            return None, True
    except Exception:
        pass
    return None, False


def lookup_sidequest_full(query_clean: str) -> dict[str, Any] | None:
    url = "https://api.sidequestvr.com/v2/apps?search=" + urllib.parse.quote(query_clean) + "&limit=3"
    try:
        items = json.loads(http_get_bytes(url, timeout=8).decode("utf-8"))
        if isinstance(items, list):
            for item in items[:3]:
                name = str(item.get("name") or "").strip()
                img = str(item.get("image_url") or item.get("app_banner") or "").strip()
                summary = html.unescape(str(item.get("summary") or "")).strip()
                if is_strong_title_match(query_clean, name, threshold=0.70):
                    return {
                        "name": name,
                        "coverUrl": img if img.startswith("https://") else "",
                        "summary": summary,
                    }
    except Exception:
        pass
    return None


def is_cyrillic(text: str) -> bool:
    return bool(re.search(r"[а-яА-ЯёЁ]", text))


def has_real_store_description(desc: str) -> bool:
    if not desc:
        return False
    stripped = desc.strip()
    if stripped.startswith("VR-приложение / игра для Meta Quest."):
        return False
    if stripped.startswith("Пакет Android:") or stripped.startswith("Состав раздачи:"):
        return False
    return len(stripped) > 40


def enrich_steam_and_sidequest(
    games: list[dict[str, Any]],
    cover_sources: dict[str, str],
    oculus_matched_ids: set[str],
    cache_path: Path,
    max_steam_details: int,
    max_sidequest: int,
) -> None:
    cache: dict[str, dict[str, Any]] = {}
    if cache_path.exists():
        try:
            cache = json.loads(cache_path.read_text(encoding="utf-8"))
        except Exception:
            cache = {}

    steam_checked = 0
    sidequest_checked = 0
    steam_limited = threading.Event()
    lock = threading.Lock()

    # Phase 1: Apply already-cached Steam / SideQuest enrichments immediately
    steam_pending: list[tuple[dict[str, Any], str]] = []
    for g in games:
        gid = g["id"]
        entry = cache.get(gid, {})
        st = entry.get("steam")
        if isinstance(st, dict) and st.get("found"):
            shots = st.get("screenshots") or []
            if shots and not g.get("screenshotUrls"):
                g["screenshotUrls"] = shots
            ru_desc = str(st.get("shortDesc") or "").strip()
            if ru_desc and is_cyrillic(ru_desc) and ru_desc[:40] not in g["description"]:
                if has_real_store_description(g["description"]):
                    g["description"] = f"{ru_desc}\n\n{g['description']}"
                else:
                    files_tail = extract_file_section(g["description"])
                    g["description"] = f"{ru_desc}\n\n{files_tail}".strip() if files_tail else ru_desc
            elif ru_desc and not has_real_store_description(g["description"]):
                files_tail = extract_file_section(g["description"])
                g["description"] = f"{ru_desc}\n\n{files_tail}".strip() if files_tail else ru_desc
            if st.get("coverUrl") and gid not in cover_sources and not g.get("posterUrl"):
                cover_sources[gid] = st["coverUrl"]
        elif "steam" not in entry and len(steam_pending) < max_steam_details:
            q = strip_release_clutter(g["title"])
            if len(q) >= 3:
                steam_pending.append((g, q))

    if steam_pending:
        print(f"[sync] Fetching Steam RU metadata & screenshots for {len(steam_pending)} games...", flush=True)

        def steam_worker(item: tuple[dict[str, Any], str]) -> None:
            nonlocal steam_checked
            g, q = item
            if steam_limited.is_set():
                return
            st_res, is_429 = lookup_steam_full(q)
            if is_429:
                if not steam_limited.is_set():
                    steam_limited.set()
                    print("[sync] Steam API rate limit (429) reached; pausing Steam queries until next run.", flush=True)
                return
            with lock:
                ent = cache.setdefault(g["id"], {})
                if st_res:
                    ent["steam"] = {"found": True, **st_res}
                    if st_res.get("screenshots") and not g.get("screenshotUrls"):
                        g["screenshotUrls"] = st_res["screenshots"]
                    ru_desc = str(st_res.get("shortDesc") or "").strip()
                    if ru_desc and is_cyrillic(ru_desc) and ru_desc[:40] not in g["description"]:
                        if has_real_store_description(g["description"]):
                            g["description"] = f"{ru_desc}\n\n{g['description']}"
                        else:
                            files_tail = extract_file_section(g["description"])
                            g["description"] = f"{ru_desc}\n\n{files_tail}".strip() if files_tail else ru_desc
                    elif ru_desc and not has_real_store_description(g["description"]):
                        files_tail = extract_file_section(g["description"])
                        g["description"] = f"{ru_desc}\n\n{files_tail}".strip() if files_tail else ru_desc
                    if st_res.get("coverUrl") and g["id"] not in cover_sources and not g.get("posterUrl"):
                        cover_sources[g["id"]] = st_res["coverUrl"]
                else:
                    ent["steam"] = {"found": False}
                steam_checked += 1
                if steam_checked % 40 == 0 or steam_checked == len(steam_pending):
                    print(f"[sync] Steam progress: {steam_checked}/{len(steam_pending)}", flush=True)
            time.sleep(0.25)

        with concurrent.futures.ThreadPoolExecutor(max_workers=4) as pool:
            list(pool.map(steam_worker, steam_pending))

    # Phase 2: SideQuest fallback for games missing OculusDB + Steam metadata
    sq_pending: list[tuple[dict[str, Any], str]] = []
    for g in games:
        gid = g["id"]
        entry = cache.get(gid, {})
        sq = entry.get("sidequest")
        if isinstance(sq, dict) and sq.get("found"):
            if gid not in oculus_matched_ids and sq.get("name"):
                g["title"] = sq["name"]
            if sq.get("summary") and not has_real_store_description(g["description"]):
                files_tail = extract_file_section(g["description"])
                g["description"] = f"{sq['summary']}\n\n{files_tail}".strip() if files_tail else sq["summary"]
            if sq.get("coverUrl") and gid not in cover_sources and not g.get("posterUrl"):
                cover_sources[gid] = sq["coverUrl"]
        elif gid not in oculus_matched_ids and "sidequest" not in entry and len(sq_pending) < max_sidequest:
            if not has_real_store_description(g["description"]) or (gid not in cover_sources and not g.get("posterUrl")):
                q = strip_release_clutter(g["title"])
                if len(q) >= 3:
                    sq_pending.append((g, q))

    if sq_pending:
        print(f"[sync] Fetching SideQuest metadata for {len(sq_pending)} games...", flush=True)

        def sq_worker(item: tuple[dict[str, Any], str]) -> None:
            nonlocal sidequest_checked
            g, q = item
            res = lookup_sidequest_full(q)
            with lock:
                ent = cache.setdefault(g["id"], {})
                if res:
                    ent["sidequest"] = {"found": True, **res}
                    if g["id"] not in oculus_matched_ids and res.get("name"):
                        g["title"] = res["name"]
                    if res.get("summary") and not has_real_store_description(g["description"]):
                        files_tail = extract_file_section(g["description"])
                        g["description"] = f"{res['summary']}\n\n{files_tail}".strip() if files_tail else res["summary"]
                    if res.get("coverUrl") and g["id"] not in cover_sources and not g.get("posterUrl"):
                        cover_sources[g["id"]] = res["coverUrl"]
                else:
                    ent["sidequest"] = {"found": False}
                sidequest_checked += 1
                if sidequest_checked % 40 == 0 or sidequest_checked == len(sq_pending):
                    print(f"[sync] SideQuest progress: {sidequest_checked}/{len(sq_pending)}", flush=True)

        with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
            list(pool.map(sq_worker, sq_pending))

    cache_path.parent.mkdir(parents=True, exist_ok=True)
    cache_path.write_text(json.dumps(cache, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")


def mirror_covers_to_repo(
    games: list[dict[str, Any]],
    cover_sources: dict[str, str],
    covers_dir: Path,
    max_mirrors: int,
) -> None:
    covers_dir.mkdir(parents=True, exist_ok=True)
    try:
        from PIL import Image  # type: ignore
    except Exception as exc:
        print(f"[sync] Pillow not installed ({exc}); falling back to direct source cover URLs.", flush=True)
        for g in games:
            src = cover_sources.get(g["id"], "")
            if src and not g.get("posterUrl"):
                g["posterUrl"] = src
        return

    tasks: list[tuple[dict[str, Any], str, Path]] = []
    reused = 0

    for g in games:
        gid = g["id"]
        local_file = covers_dir / f"{gid}.jpg"
        if local_file.exists() and local_file.stat().st_size > 1500:
            g["posterUrl"] = f"{RAW_COVERS_BASE}/{gid}.jpg"
            reused += 1
            continue

        src = cover_sources.get(gid) or g.get("posterUrl", "")
        if src and src.startswith("https://") and not src.startswith(RAW_COVERS_BASE):
            if len(tasks) < max_mirrors:
                tasks.append((g, src, local_file))
            elif not g.get("posterUrl"):
                g["posterUrl"] = src

    if not tasks:
        print(f"[sync] Mirrored covers already present on disk: {reused}.", flush=True)
        return

    print(f"[sync] Mirroring & compressing {len(tasks)} covers to {covers_dir} (reused={reused})...", flush=True)
    ok_count = 0
    done_count = 0
    lock = threading.Lock()

    def mirror_one(item: tuple[dict[str, Any], str, Path]) -> None:
        nonlocal ok_count, done_count
        g, src_url, out_file = item
        mirrored_ok = False
        try:
            img_bytes = http_get_bytes(src_url, timeout=10)
            with Image.open(io.BytesIO(img_bytes)) as im:
                im = im.convert("RGB")
                im.thumbnail((440, 440))
                out_buf = io.BytesIO()
                im.save(out_buf, format="JPEG", quality=78, optimize=True)
                out_file.write_bytes(out_buf.getvalue())
                mirrored_ok = True
        except Exception:
            mirrored_ok = False

        with lock:
            if mirrored_ok:
                g["posterUrl"] = f"{RAW_COVERS_BASE}/{g['id']}.jpg"
                ok_count += 1
            elif src_url.startswith("https://"):
                # Keep direct non-expired Steam/SideQuest URL if external oculuscdn fetch failed
                if "scontent" not in src_url and "oculuscdn" not in src_url:
                    g["posterUrl"] = src_url
            done_count += 1
            if done_count % 100 == 0 or done_count == len(tasks):
                print(f"[sync] Covers mirrored: {done_count}/{len(tasks)} (saved={ok_count})", flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=12) as pool:
        list(pool.map(mirror_one, tasks))


def load_existing_catalog(output_root: Path) -> dict[str, dict[str, Any]]:
    by_id: dict[str, dict[str, Any]] = {}
    candidates = [
        output_root / "catalog_2420.json",
        output_root / "catalog" / "catalog_2420.json",
        output_root / "docs" / "catalog_2420.json",
    ]
    for candidate in candidates:
        if not candidate.exists():
            continue
        try:
            data = json.loads(candidate.read_text(encoding="utf-8"))
            for item in data.get("games", []):
                gid = str(item.get("id", "")).strip()
                if gid:
                    by_id[gid] = item
            if by_id:
                print(f"[sync] Loaded {len(by_id)} existing games from {candidate}.", flush=True)
                break
        except Exception as exc:
            print(f"[sync] Warning reading {candidate}: {exc}")
    return by_id


def main() -> int:
    parser = argparse.ArgumentParser()
    parser.add_argument("--output-root", default=".", help="Repository root where catalog_2420.json lives")
    parser.add_argument("--import-jsonl", default="", help="Optional JSONL from LocalMetadataHarvester")
    parser.add_argument("--pvc-file", default="", help="Optional pre-fetched PVC JSON file")
    parser.add_argument("--skip-swarm", action="store_true", help="Skip Python libtorrent swarm lookup")
    parser.add_argument("--max-steam-details", type=int, default=220, help="Max new Steam RU metadata queries per run")
    parser.add_argument("--max-sidequest", type=int, default=200, help="Max new SideQuest queries per run")
    parser.add_argument("--max-mirror-covers", type=int, default=1600, help="Max new covers to mirror locally per run")
    args = parser.parse_args()

    output_root = Path(args.output_root).resolve()
    existing_by_id = load_existing_catalog(output_root)
    existing_by_hash = {
        str(v.get("infoHash", "")).lower(): v
        for v in existing_by_id.values()
        if str(v.get("infoHash", "")).strip()
    }

    if args.pvc_file and Path(args.pvc_file).exists():
        pvc_bytes = Path(args.pvc_file).read_bytes()
    else:
        print(f"[sync] Fetching PVC index: {PVC_URL}", flush=True)
        pvc_bytes = http_get_bytes(PVC_URL)

    pvc_map = parse_pvc_json(pvc_bytes)
    print(f"[sync] Loaded {len(pvc_map)} active torrent hashes from PVC.", flush=True)

    atom_map: dict[str, dict[str, Any]] = {}
    try:
        print(f"[sync] Fetching Atom feed: {ATOM_URL}", flush=True)
        atom_map = parse_atom_feed(http_get_bytes(ATOM_URL))
        print(f"[sync] Loaded {len(atom_map)} Atom entries.", flush=True)
    except Exception as exc:
        print(f"[sync] Warning fetching Atom feed: {exc}")

    imported_map = load_imported_jsonl(Path(args.import_jsonl)) if args.import_jsonl else {}

    swarm_resolved: dict[str, dict[str, Any]] = {}
    if not args.skip_swarm:
        unresolved: list[dict[str, Any]] = []
        for tid, p in pvc_map.items():
            gid = f"t-{tid}"
            ih = p["infoHash"].lower()
            prev = existing_by_id.get(gid) or existing_by_hash.get(ih)
            in_atom = tid in atom_map
            in_import = ih in imported_map
            has_good_title = bool(prev and prev.get("title") and prev.get("infoHash", "").lower() == ih)
            if not in_atom and not in_import and not has_good_title:
                unresolved.append(p)
        unresolved.sort(key=lambda x: (x["seeders"], x["regTime"]), reverse=True)
        budget = 180 if len(existing_by_id) >= 1400 else METADATA_BUDGET_SECONDS
        swarm_resolved = resolve_via_libtorrent(unresolved[:MAX_LOOKUP_CANDIDATES], budget)

    oculus_by_pkg, oculus_by_name = load_oculusdb_index(output_root / "scripts" / "oculusdb_cache.json")

    games: list[dict[str, Any]] = []
    cover_sources: dict[str, str] = {}
    oculus_matched_ids: set[str] = set()

    for tid, p in pvc_map.items():
        gid = f"t-{tid}"
        ih = p["infoHash"].lower()
        atom = atom_map.get(tid)
        swarm = imported_map.get(ih) or swarm_resolved.get(ih)
        prev = existing_by_id.get(gid)
        if prev and prev.get("infoHash", "").lower() != ih:
            prev = None
        if not prev:
            prev = existing_by_hash.get(ih)

        title = ""
        category = "VR-игры"
        tags: list[str] = ["Meta Quest"]
        version = ""
        package_name = ""
        description = ""
        poster_url = ""
        screenshot_urls: list[str] = []
        updated_at = p["updatedAt"]

        if atom:
            title = atom["title"]
            category = atom["category"]
            tags = atom["tags"] or tags
            version = atom["version"]
            if atom["updatedAt"]:
                updated_at = atom["updatedAt"]

        if swarm:
            if not title:
                title = swarm["title"]
            if category == "VR-игры" and swarm["category"] != "VR-игры":
                category = swarm["category"]
            if swarm["packageName"]:
                package_name = swarm["packageName"]
            if swarm["version"] and not version:
                version = swarm["version"]
            if swarm["tags"]:
                tags = list(dict.fromkeys(tags + swarm["tags"]))[:6]
            if swarm["description"]:
                description = swarm["description"]

        if prev:
            if not title:
                title = prev.get("title", "")
            if category == "VR-игры" and prev.get("category"):
                category = prev.get("category", "VR-игры")
            if not package_name:
                package_name = prev.get("packageName", "")
            if not version:
                version = prev.get("version", "")
            if not description:
                description = prev.get("description", "")
            if len(tags) <= 1 and prev.get("tags"):
                tags = prev.get("tags", tags)
            poster_url = prev.get("posterUrl", "")
            screenshot_urls = prev.get("screenshotUrls", []) or []

        if not title:
            continue

        # Extract packageName from `<package>.apk` torrent titles
        if not package_name and title.lower().endswith(".apk"):
            stem = title[:-4].strip()
            if "." in stem and " " not in stem:
                package_name = stem

        # Known package overrides (QGO, 4XVR, SKYBOX, etc.)
        for pv in normalize_package_variants(package_name):
            if pv in KNOWN_PACKAGE_OVERRIDES:
                ov_title, ov_cat = KNOWN_PACKAGE_OVERRIDES[pv]
                title = ov_title
                category = ov_cat
                package_name = pv
                break

        # Enrich from OculusDB (1st pass: exact packageName, 2nd pass: normalized title)
        oc_match = None
        for pv in normalize_package_variants(package_name):
            oc_match = oculus_by_pkg.get(pv)
            if oc_match:
                break
        if oc_match is None:
            key = normalize_match_key(title)
            if len(key) >= 4:
                oc_match = oculus_by_name.get(key)

        if oc_match is not None:
            oculus_matched_ids.add(gid)
            title = oc_match["title"]
            if oc_match["packageName"]:
                package_name = oc_match["packageName"]
            category = map_oculus_genres(oc_match["genres"], title)

            extra_tags = list(tags)
            if oc_match["publisher"] and len(oc_match["publisher"]) <= 24:
                extra_tags.append(oc_match["publisher"])
            hmds = oc_match["hmds"]
            if "EUREKA" in hmds and "Quest 3" not in extra_tags:
                extra_tags.append("Quest 3")
            if "HOLLYWOOD" in hmds and "Quest 2" not in extra_tags:
                extra_tags.append("Quest 2")
            tags = list(dict.fromkeys(extra_tags))[:6]

            oc_desc = oc_match["description"]
            files_tail = extract_file_section(description)
            if oc_desc and not has_real_store_description(description):
                description = f"{oc_desc}\n\n{files_tail}".strip() if files_tail else oc_desc

            if oc_match["img"]:
                cover_sources[gid] = oc_match["img"]
        else:
            # Clean raw release noise from titles not in OculusDB (unless already clean Cyrillic/store title)
            if title.lower().endswith(".apk") or re.search(r"-(VRP|VRLOC|NIF)\b|\bv\d{3,}\+", title, re.IGNORECASE):
                title = strip_release_clutter(title)
            if category == "VR-игры":
                category = infer_category(title)

        if not description:
            description = f"VR-приложение / игра для Meta Quest. Размер раздачи: {p['sizeText']}."

        games.append(
            {
                "id": gid,
                "infoHash": ih,
                "title": title,
                "packageName": package_name,
                "version": version,
                "category": category,
                "tags": tags,
                "sizeBytes": p["sizeBytes"],
                "sizeText": p["sizeText"],
                "seeders": p["seeders"],
                "leechers": p["leechers"],
                "description": description,
                "posterUrl": poster_url,
                "screenshotUrls": screenshot_urls,
                "magnetUri": build_magnet_uri(ih, title),
                "torrentUrl": "",
                "updatedAt": updated_at,
            }
        )

    games.sort(key=lambda g: (g.get("seeders", 0), g.get("updatedAt", ""), g.get("sizeBytes", 0)), reverse=True)

    enrich_steam_and_sidequest(
        games=games,
        cover_sources=cover_sources,
        oculus_matched_ids=oculus_matched_ids,
        cache_path=output_root / "scripts" / "metadata_cache.json",
        max_steam_details=args.max_steam_details,
        max_sidequest=args.max_sidequest,
    )

    mirror_covers_to_repo(
        games=games,
        cover_sources=cover_sources,
        covers_dir=output_root / "covers",
        max_mirrors=args.max_mirror_covers,
    )

    if not games:
        print("[sync] No named games resolved; keeping existing files.")
        return 0

    manifest = {
        "schemaVersion": 1,
        "catalogTitle": "Каталог VR-игр Meta Quest",
        "updatedAt": dt.datetime.now(tz=dt.timezone.utc).strftime("%Y-%m-%d"),
        "games": games,
    }

    rendered = json.dumps(manifest, ensure_ascii=False, indent=2) + "\n"
    targets = [
        output_root / "catalog_2420.json",
        output_root / "docs" / "catalog_2420.json",
    ]
    for out_path in targets:
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(rendered, encoding="utf-8")

    with_covers = sum(1 for g in games if g.get("posterUrl"))
    with_shots = sum(1 for g in games if g.get("screenshotUrls"))
    with_rich_desc = sum(1 for g in games if has_real_store_description(g.get("description", "")))
    with_pkg = sum(1 for g in games if g.get("packageName"))
    print(
        f"[sync] Wrote {len(games)} games (covers={with_covers}, shots={with_shots}, "
        f"storeDesc={with_rich_desc}, pkg={with_pkg}) to {len(targets)} files.",
        flush=True,
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
