#!/usr/bin/env python3
"""
Builds and updates the public Meta Quest VR catalog JSON (`catalog_2420.json`)
from official HTTP 200 JSON/Atom endpoints, BitTorrent swarm ut_metadata,
and public Steam / SideQuest cover APIs.
"""

from __future__ import annotations

import argparse
import concurrent.futures
import datetime as dt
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

MAX_LOOKUP_CANDIDATES = int(os.environ.get("CATALOG_MAX_LOOKUPS", "1700"))
METADATA_BUDGET_SECONDS = int(os.environ.get("CATALOG_METADATA_BUDGET_SEC", "420"))
SLIDING_WINDOW_SIZE = 180
PER_TORRENT_TIMEOUT_SEC = 28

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
    r"^(?:com|org|net|io|de|jp|ru|uk|fr|games|vr|oculus|unity|unreal|alvr|icosa)\.[A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+$"
)
OBB_FILE_RE = re.compile(r"^(?:main|patch)\.\d+\.([A-Za-z0-9_]+(?:\.[A-Za-z0-9_]+)+)\.obb$", re.IGNORECASE)
VERSION_TOKEN_RE = re.compile(r"(?:^|[\s_\[\(])v(\d+(?:\.\d+){0,3}[A-Za-z]?)(?:$|[\s_\]\)])", re.IGNORECASE)
HEX40_RE = re.compile(r"^[0-9a-fA-F]{40}$")
MAGNET_HASH_RE = re.compile(r"urn:btih:([0-9a-fA-F]{40})")
TOPIC_ID_RE = re.compile(r"(?:/t/|viewtopic\.php\?t=)(\d+)")

STOPWORDS = {"vr", "the", "a", "an", "of", "for", "and", "in", "to", "edition", "meta", "quest", "oculus"}


def http_get_bytes(url: str, timeout: int = 25) -> bytes:
    req = urllib.request.Request(
        url,
        headers={
            "User-Agent": "Mozilla/5.0 (X11; Linux x86_64) AppleWebKit/537.36 (KHTML, like Gecko) Chrome/131.0.0.0 Safari/537.36",
            "Accept": "application/json, application/atom+xml, application/xml, text/xml, */*",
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
        ("Шутер", ["шутер", "shooter", "fps", "doom", "zdoom", "pavlov", "contractors", "breachers", "tactical", "sniper", "arizona", "resident"]),
        ("Ритм", ["ритм", "rhythm", "beat saber", "synth riders", "pistol whip", "music", "dance", "unplugged"]),
        ("Спорт", ["спорт", "sport", "tennis", "golf", "boxing", "fitness", "eleven", "thrill", "climb", "kayak"]),
        ("Хоррор", ["хоррор", "horror", "zombie", "walking dead", "phasmo", "fnaf", "exorcist"]),
        ("Симулятор", ["симулятор", "sim", "flight", "racing", "craft", "cooking", "farm", "pcvr", "emu", "citra", "jobsimulator", "virtual desktop"]),
        ("Головоломка", ["головолом", "puzzle", "tetris", "room", "moss", "myst", "red matter", "bricktales"]),
        ("Приключения", ["приключ", "adventure", "rpg", "quest", "story", "assassin", "batman", "metro", "asgard", "wrath"]),
        ("Творчество", ["творчеств", "рисован", "paint", "sculpt", "brush", "gravity sketch", "vermilion"]),
        ("Утилиты VR", ["утилит", "alvr", "virtual desktop", "player", "skybox", "4xvr", "moon", "launcher", "streaming"]),
        ("Экшен", ["экшен", "action", "bonelab", "blade", "sorcery", "superhot", "arcade", "аркад", "sandbox", "песочниц"]),
    ]
    for cat, keywords in mapping:
        if any(k in low for k in keywords):
            return cat
    return "VR-игры"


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
    preview_lines = [f"• {p} ({format_size_human(sz)})" for p, sz in sorted_files[:7] if sz > 0]
    desc_parts = []
    if detected_pkg:
        desc_parts.append(f"Пакет Android: {detected_pkg}")
    if preview_lines:
        desc_parts.append("Состав раздачи:\n" + "\n".join(preview_lines))
    return detected_pkg, tags, "\n\n".join(desc_parts)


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


def resolve_via_libtorrent(candidates: list[dict[str, Any]]) -> dict[str, dict[str, Any]]:
    resolved: dict[str, dict[str, Any]] = {}
    if not candidates:
        return resolved

    try:
        import libtorrent as lt  # type: ignore
    except Exception as exc:
        print(f"[sync] libtorrent not installed ({exc}); skipping swarm metadata lookup.")
        return resolved

    print(f"[sync] Starting libtorrent metadata resolution for {len(candidates)} hashes (budget={METADATA_BUDGET_SECONDS}s)...")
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

    while active and (time.monotonic() - started) < METADATA_BUDGET_SECONDS:
        now = time.monotonic()
        if (now - last_log) >= 30.0:
            print(
                f"[sync] Progress: resolved={len(resolved)}, active={len(active)}, "
                f"remaining={len(queue)}, elapsed={now - started:.0f}s"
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

    print(f"[sync] Resolved metadata for {len(resolved)} torrents in {time.monotonic() - started:.1f}s.")
    return resolved


def strip_noise_for_cover_search(raw_title: str) -> str:
    s = raw_title.strip()
    if s.lower().endswith(".apk"):
        # e.g. xyz.skybox.player.ovr.apk -> "skybox player"
        stem = s[:-4]
        if "." in stem:
            generic = {"com", "org", "net", "xyz", "cn", "io", "de", "uk", "ru", "vr", "ovr", "quest", "santacruz", "eureka", "android", "app", "apk", "games", "studio", "oculus"}
            parts = [p for p in stem.split(".") if p and p.lower() not in generic]
            if len(parts) >= 2 and parts[0].lower().endswith("labs"):
                parts = parts[1:]
            s = " ".join(parts[-2:] if len(parts) > 2 else parts) if parts else stem.split(".")[-1]
    s = re.sub(r"-(VRP|VRLOC|NIF|ROOKIE|QUEST).*$", "", s, flags=re.IGNORECASE)
    s = re.sub(r"\(.*?\)", " ", s)
    s = re.sub(r"\+\s*(All DLC|QuestPatcher|with assets).*$", "", s, flags=re.IGNORECASE)
    s = re.sub(r"\bv\.?\s*\d+.*$", "", s, flags=re.IGNORECASE)
    s = re.sub(r"[-_:]+", " ", s)
    s = re.sub(r"\s{2,}", " ", s).strip()
    return s


def tokenize_title(s: str) -> set[str]:
    tokens = set(re.findall(r"[a-z0-9]{2,}", s.lower()))
    return {t for t in tokens if t not in STOPWORDS}


def is_strong_title_match(query_clean: str, candidate_name: str) -> bool:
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
        return q_toks.issubset(c_toks) and len(c_toks) <= 4
    overlap = len(common) / float(len(q_toks))
    return overlap >= 0.65


def lookup_steam_cover(query_clean: str) -> tuple[str, bool]:
    """Returns (poster_url, rate_limited)."""
    url = "https://store.steampowered.com/api/storesearch/?term=" + urllib.parse.quote(query_clean) + "&l=english&cc=US"
    try:
        data = json.loads(http_get_bytes(url, timeout=6).decode("utf-8"))
        for item in data.get("items", [])[:4]:
            name = str(item.get("name", ""))
            appid = item.get("id")
            if appid and is_strong_title_match(query_clean, name):
                return f"https://shared.fastly.steamstatic.com/store_item_assets/steam/apps/{appid}/header.jpg", False
    except urllib.error.HTTPError as e:
        if e.code == 429:
            return "", True
    except Exception:
        pass
    return "", False


def lookup_sidequest_cover(query_clean: str) -> str:
    url = "https://api.sidequestvr.com/v2/apps?search=" + urllib.parse.quote(query_clean) + "&limit=3"
    try:
        items = json.loads(http_get_bytes(url, timeout=6).decode("utf-8"))
        if isinstance(items, list):
            for item in items[:3]:
                name = str(item.get("name", ""))
                img = str(item.get("image_url", "") or item.get("app_banner", "")).strip()
                if img.startswith("https://") and is_strong_title_match(query_clean, name):
                    return img
    except Exception:
        pass
    return ""


def enrich_covers(games: list[dict[str, Any]], cache_path: Path, max_covers: int) -> None:
    if max_covers <= 0:
        return

    cache: dict[str, str] = {}
    if cache_path.exists():
        try:
            cache = json.loads(cache_path.read_text(encoding="utf-8"))
        except Exception:
            cache = {}

    pending: list[tuple[dict[str, Any], str]] = []
    for g in games:
        if g.get("posterUrl"):
            continue
        gid = g["id"]
        if gid in cache:
            if cache[gid]:
                g["posterUrl"] = cache[gid]
            continue
        query_clean = strip_noise_for_cover_search(g["title"])
        if len(query_clean) < 3:
            cache[gid] = ""
            continue
        if len(pending) < max_covers:
            pending.append((g, query_clean))

    if not pending:
        print(f"[sync] Covers up to date (total cached={len(cache)}).", flush=True)
        return

    print(f"[sync] Looking up covers for {len(pending)} titles (parallel)...", flush=True)
    steam_limited = threading.Event()
    matched = 0
    done = 0
    lock = threading.Lock()

    def worker(item: tuple[dict[str, Any], str]) -> None:
        nonlocal matched, done
        g, query_clean = item
        poster = ""
        if not steam_limited.is_set():
            poster, is_429 = lookup_steam_cover(query_clean)
            if is_429 and not steam_limited.is_set():
                steam_limited.set()
                print("[sync] Steam API rate limit (429) hit; continuing with SideQuest API.", flush=True)
        if not poster:
            poster = lookup_sidequest_cover(query_clean)
        with lock:
            cache[g["id"]] = poster
            if poster:
                g["posterUrl"] = poster
                matched += 1
            done += 1
            if done % 50 == 0 or done == len(pending):
                print(f"[sync] Covers progress: {done}/{len(pending)} checked, {matched} matched.", flush=True)

    with concurrent.futures.ThreadPoolExecutor(max_workers=6) as pool:
        list(pool.map(worker, pending))

    cache_path.parent.mkdir(parents=True, exist_ok=True)
    cache_path.write_text(json.dumps(cache, ensure_ascii=False, indent=2) + "\n", encoding="utf-8")
    print(f"[sync] Cover enrichment checked {done} titles, matched {matched} new posters (total cached={len(cache)}).", flush=True)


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
                print(f"[sync] Loaded {len(by_id)} existing games from {candidate}.")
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
    parser.add_argument("--max-covers", type=int, default=80, help="Max new cover lookups per run")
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
        print(f"[sync] Fetching PVC index: {PVC_URL}")
        pvc_bytes = http_get_bytes(PVC_URL)

    pvc_map = parse_pvc_json(pvc_bytes)
    print(f"[sync] Loaded {len(pvc_map)} active torrent hashes from PVC.")

    atom_map: dict[str, dict[str, Any]] = {}
    try:
        print(f"[sync] Fetching Atom feed: {ATOM_URL}")
        atom_map = parse_atom_feed(http_get_bytes(ATOM_URL))
        print(f"[sync] Loaded {len(atom_map)} Atom entries.")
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
        swarm_resolved = resolve_via_libtorrent(unresolved[:MAX_LOOKUP_CANDIDATES])

    games: list[dict[str, Any]] = []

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
            screenshot_urls = prev.get("screenshotUrls", [])

        if not title:
            continue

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

    enrich_covers(games, output_root / "scripts" / "cover_cache.json", args.max_covers)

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
    with_pkg = sum(1 for g in games if g.get("packageName"))
    print(f"[sync] Wrote {len(games)} games ({with_covers} with covers, {with_pkg} with packageName) to {len(targets)} files.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
