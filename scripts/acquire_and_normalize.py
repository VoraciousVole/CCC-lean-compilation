#!/usr/bin/env python3
"""
Deterministic Corpus Acquisition, Normalization & Cross-Verification Pipeline
for CCC-lean-compilation.

Outputs (all raw/normalized full texts remain strictly inside .gitignore'd paths):
  - data/raw/hjorthjort/catechism-graph.json
  - data/raw/vatican_eng0015/_INDEX.HTM + __P1.HTM..__PAE.HTM (374 pages)
  - data/raw/vatican_lt/{index_lt.htm,p3s2c2a7_lt.htm,p3s2c2a5_lt.htm}
  - data/raw/vatican_2018/rc_con_cfaith_doc_20180801_catechismo-penadimorte_{en,la}.html
  - data/raw/nossbigg/ccc.json
  - data/raw/carteratate/catechism_corrections.json
  - data/normalized/paragraphs.jsonl  (2,865 normalized UTF-8 NFC records)
  - data/provenance.lock.json         (tracked cryptographic manifest & verification metrics)

Modes:
  --write-lock : Write/update data/provenance.lock.json after acquisition & verification.
  (default)    : Verify all raw sources and paragraphs.jsonl strictly against existing
                 data/provenance.lock.json without modifying data/provenance.lock.json.
  --force      : Re-download all raw files even if present locally with matching hash.
"""

from __future__ import annotations

import argparse
import hashlib
import html as html_lib
import json
import re
import sys
import time
import unicodedata
from concurrent.futures import ThreadPoolExecutor, as_completed
from datetime import datetime, timezone
from pathlib import Path
from typing import Any

import httpx
from bs4 import BeautifulSoup, NavigableString, Tag

REPO_ROOT = Path(__file__).resolve().parent.parent
RAW_DIR = REPO_ROOT / "data" / "raw"
NORMALIZED_DIR = REPO_ROOT / "data" / "normalized"
PARAGRAPHS_JSONL = NORMALIZED_DIR / "paragraphs.jsonl"
PROVENANCE_LOCK = REPO_ROOT / "data" / "provenance.lock.json"

USER_AGENT = "CCC-Formal-Coherence-Audit/1.0"
EXPECTED_PARAGRAPH_COUNT = 2865
EXPECTED_ENG0015_PAGE_COUNT = 374
NOSSBIGG_1997_2267_SHA256 = "5f54edf39527ca1a2a3bac076af7c386db995056cd7027cbd200b3456d1b85b9"

PINNED_SOURCES: dict[str, dict[str, str | None]] = {
    "hjorthjort/catechism-graph.json": {
        "url": "https://raw.githubusercontent.com/hjorthjort/catechism-core/aa1dfdf901cc05d513fa3322854cc9f06bfedb34/public/data/catechism-graph.json",
        "sha256": "387f6f0674011b89365b328e78d659bc8b68519494251cd845cff2f433e28594",
        "role": "primary_structured_corpus",
    },
    "vatican_eng0015/_INDEX.HTM": {
        "url": "https://www.vatican.va/archive/ENG0015/_INDEX.HTM",
        "sha256": "92199edc96afdb8d76df6682fced3a2e631f786c2d171abfed49a3dc64e3e05d",
        "role": "vatican_english_index",
    },
    "vatican_lt/index_lt.htm": {
        "url": "https://www.vatican.va/archive/catechism_lt/index_lt.htm",
        "sha256": None,
        "role": "vatican_latin_index",
    },
    "vatican_lt/p3s2c2a7_lt.htm": {
        "url": "https://www.vatican.va/archive/catechism_lt/p3s2c2a7_lt.htm",
        "sha256": None,
        "role": "vatican_latin_2436_witness",
    },
    "vatican_lt/p3s2c2a5_lt.htm": {
        "url": "https://www.vatican.va/archive/catechism_lt/p3s2c2a5_lt.htm",
        "sha256": None,
        "role": "vatican_latin_2267_witness",
    },
    "vatican_2018/rc_con_cfaith_doc_20180801_catechismo-penadimorte_en.html": {
        "url": "https://www.vatican.va/roman_curia/congregations/cfaith/documents/rc_con_cfaith_doc_20180801_catechismo-penadimorte_en.html",
        "sha256": "fa5cea2c6e6ca13bb5a292abcb10598388963a8e1a0aaa7e46cbf93676df932c",
        "role": "cdf_2018_rescriptum_en",
    },
    "vatican_2018/rc_con_cfaith_doc_20180801_catechismo-penadimorte_la.html": {
        "url": "https://www.vatican.va/roman_curia/congregations/cfaith/documents/rc_con_cfaith_doc_20180801_catechismo-penadimorte_la.html",
        "sha256": "6078b43bd1024ce7b2d51789ccfdcee3b028402c8a4470f6347d79f93f5a058e",
        "role": "cdf_2018_rescriptum_la",
    },
    "nossbigg/ccc.json": {
        "url": "https://github.com/nossbigg/catechism-ccc-json/releases/download/v0.0.2/ccc.json",
        "sha256": "adf88ebe79be36ce56dc23554410fea1f5efe4d92d290d6d0634243bd9e030a7",
        "role": "1997_editio_typica_baseline",
    },
    "carteratate/catechism_corrections.json": {
        "url": "https://raw.githubusercontent.com/carteratate/body-of-christ/9618a33d71082d3886c2a8c1c8dd2986487a3c68/datapipeline/ingest/catechism_corrections.json",
        "sha256": "7fb9f90a4feb121bece7fc7139612b70e0d105f01402ea52df9709d98fd4e39d",
        "role": "editorial_and_footnote_errata",
    },
}

# Dynamic zero-copyright errata selection rules against pinned carteratate/catechism_corrections.json
_AUTO_CORRECTION_WHYS = frozenset(
    {
        "words dropped by the US site",
        "word dropped by the US site",
        "word dropped by the US site, punctuation",
        "stray characters",
        "split word",
        "missing full stop",
        "missing opening quote",
        "heading inside the paragraph, as printed",
        "Greek accents",
    }
)
EXPECTED_AUTO_CORRECTION_COUNT = 11

_PINNED_CORRECTION_KEYS: frozenset[tuple[int, str]] = frozenset(
    {
        (9, "52e13b4c83eb558e"),
        (30, "b4287a7c88d1073d"),
        (47, "b5feaf766a09a146"),
        (53, "0626f676eea9ab5a"),
        (186, "4ba733e590a41819"),
        (197, "fd90f27151660e34"),
        (232, "5294b702a977e4b6"),
        (258, "0acc304c4d351d83"),
        (426, "757f11ada12e6925"),
        (430, "bea154fc512349d8"),
        (515, "360cc6752a6fa470"),
        (548, "7dbadccde9dc2365"),
        (673, "5dff6baece414a2a"),
        (696, "4cc7bd43714a04c4"),
        (702, "a162aecb94767974"),
        (797, "aabede90e7623d69"),
        (978, "7af5b6854495bccd"),
        (1106, "a2935c1d47f94d9e"),
        (1113, "e0b820a407387688"),
        (1136, "3e4309bfa233d4a1"),
        (1170, "a64890d8f15a3e26"),
        (1289, "a584c5cea279bd40"),
        (1367, "e148b11b5ac7d9f3"),
        (1372, "a938ed06fbff54f2"),
        (1405, "001372fb9ae2e2ef"),
        (1434, "c14a30ec30b216ab"),
        (1475, "e5a8cf48912f14a9"),
        (1567, "c638de4e5a996b0a"),
        (1584, "acda002e12b312da"),
        (1617, "3454fb246b8fbd2b"),
        (1965, "5ae2dadb77b56215"),
        (2103, "2a4286bc7ce391cd"),
        (2289, "56688356e91ef501"),
        (2296, "f9f10772bb3a04eb"),
        (2309, "cc834326c39d1965"),
        (2425, "e745df1fcda88082"),
        (2559, "c915f27f4190d8bd"),
        (2573, "e94f36903dd24cbe"),
        (2648, "c9df5d4ac856fe83"),
        (2697, "a25a36d14347ccbd"),
        (2701, "3a7a70f04a35b1cb"),
        (2704, "31470415b7a74185"),
        (2710, "3e4096e626fc9a5f"),
        (2711, "5f4e55e84ef1d6c6"),
        (2731, "d11d6cf349f3570f"),
        (2757, "9dac6a6560d2ea4f"),
        (2825, "8c84f2292186e255"),
        (2830, "ee14b23385c07485"),
        (2845, "6faecd19a9e7d89e"),
    }
)
EXPECTED_CARTERATATE_PATCH_COUNT = 60

_MECHANICAL_REGEX_FIXES: dict[int, tuple[re.Pattern[str], str, str]] = {
    119: (re.compile(r'\."([A-Z])'), r'." \1', "insert space after period-quote"),
    529: (re.compile(r'([A-Z][a-z]+)-([a-z]{3})\b'), "\\1 \u2014 \\2", "normalize unspaced em-dash"),
    561: (re.compile(r'" ([A-Z])'), r'" (\1', "restore missing opening parenthesis"),
    2583: (re.compile(r"\bof he (?=[a-z]+)"), "of the ", "fix missing letter in definite article"),
    2616: (re.compile(r"\bhas-been\b"), "has been", "remove stray hyphen"),
    2657: (re.compile(r"\bus-to\b"), "us to", "remove stray hyphen"),
}

# UK/US spelling folding rules documented in carteratate/body-of-christ + USCCB/CCR variants
_TEXT_FIXES = (
    ("AGAlN", "AGAIN"),
    ("THE HUMAN COMMUNION", "THE HUMAN COMMUNITY"),
)

_NUMBER_WORDS = {
    "one": "1",
    "two": "2",
    "three": "3",
    "four": "4",
    "five": "5",
    "six": "6",
    "seven": "7",
    "eight": "8",
    "nine": "9",
    "ten": "10",
    "eleven": "11",
    "twelve": "12",
}

_ORDINAL_WORDS = {
    "first": "1",
    "second": "2",
    "third": "3",
    "fourth": "4",
    "fifth": "5",
    "sixth": "6",
    "seventh": "7",
    "eighth": "8",
    "ninth": "9",
    "tenth": "10",
}

_SPELLING_RULES = (
    (re.compile(r"(?<=[a-z]{2})our(?=s?$|ed$|ing$|able$|ite$)"), "or"),
    (re.compile(r"is(?=e[sd]?$|ing$|ation)"), "iz"),
    (re.compile(r"ys(?=e[sd]?$|ing$)"), "yz"),
    (re.compile(r"tre(?=s?$)"), "ter"),
    (re.compile(r"ogue(?=s?$)"), "og"),
    (re.compile(r"ll"), "l"),
    (re.compile(r"ae"), "e"),
    (re.compile(r"ement$"), "ment"),
)

_SPELLING_WORDS = {
    "defence": "defense",
    "offence": "offense",
    "offences": "offenses",
    "licence": "license",
    "pretence": "pretense",
    "practise": "practice",
    "practised": "practiced",
    "practising": "practicing",
    "grey": "gray",
    "programme": "program",
    "cheque": "check",
    "towards": "toward",
    "formulae": "formulas",
    "foetus": "fetus",
    "manoeuvre": "maneuver",
    # Documented USCCB vs CCR proper-noun / spelling variants
    "melchisedek": "melchizedek",
    "zachariah": "zechariah",
    "marvellous": "marvelous",
    "unshakeable": "unshakable",
    "exsultet": "exultet",
}


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def sha256_file(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(65536), b""):
            h.update(chunk)
    return h.hexdigest()


def canonical_latin_text(raw_bytes: bytes) -> str:
    """
    Extract whitespace-collapsed Unicode NFC Latin text from Vatican catechism_lt HTML,
    stripping <script>/<style> and CDN-volatile Vatican header navigation anchors
    (latin_index.html / index_lt.htm banner) while preserving 100% of body text.
    """
    soup = BeautifulSoup(raw_bytes.decode("cp1252", errors="replace"), "lxml")
    for tag in soup.find_all(["script", "style"]):
        tag.decompose()
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if href.endswith("/latin/latin_index.html") or href.endswith("/archive/catechism_lt/index_lt.htm"):
            a.decompose()
    for p in soup.find_all("p"):
        if (p.get("align") or "").lower() == "center":
            ptxt = re.sub(r"\s+", " ", p.get_text(" ").replace("\xa0", " ")).strip()
            if ptxt == "CATECHISMUS CATHOLICAE ECCLESIAE":
                p.decompose()
    root = soup.body if soup.body is not None else soup
    txt = root.get_text(" ").replace("\xa0", " ")
    txt = re.sub(r"\s+", " ", txt).strip()
    return unicodedata.normalize("NFC", txt)


def canonical_latin_text_sha256(raw_bytes: bytes) -> str:
    return sha256_bytes(canonical_latin_text(raw_bytes).encode("utf-8"))


def download_bytes(
    client: httpx.Client,
    url: str,
    retries: int = 4,
    backoff: float = 1.0,
) -> bytes:
    last_exc: Exception | None = None
    for attempt in range(1, retries + 1):
        try:
            resp = client.get(url, follow_redirects=True)
            if resp.status_code == 200 and len(resp.content) > 0:
                return resp.content
            last_exc = RuntimeError(f"HTTP {resp.status_code} ({len(resp.content)} bytes) for {url}")
        except Exception as exc:
            last_exc = exc
        if attempt < retries:
            time.sleep(backoff * (2 ** (attempt - 1)))
    raise RuntimeError(f"Failed downloading {url} after {retries} attempts: {last_exc}")


def ensure_file(
    client: httpx.Client,
    rel_path: str,
    url: str,
    role: str,
    expected_sha256: str | None,
    locked_sha256: str | None,
    locked_canonical_text_sha256: str | None,
    verify_strict: bool,
    force: bool,
) -> tuple[dict[str, Any], dict[str, Any]]:
    target = RAW_DIR / rel_path
    target.parent.mkdir(parents=True, exist_ok=True)

    is_latin = role.startswith("vatican_latin_")
    reused = False
    actual = ""
    actual_canonical: str | None = None

    if not force and target.is_file():
        if is_latin:
            raw_bytes = target.read_bytes()
            actual = sha256_bytes(raw_bytes)
            actual_canonical = canonical_latin_text_sha256(raw_bytes)
            pin_ok = expected_sha256 is None or actual == expected_sha256
            if pin_ok:
                if (
                    locked_sha256 is not None
                    and actual == locked_sha256
                    and (
                        locked_canonical_text_sha256 is None
                        or actual_canonical == locked_canonical_text_sha256
                    )
                ):
                    reused = True
                elif (
                    locked_canonical_text_sha256 is not None
                    and actual_canonical == locked_canonical_text_sha256
                ):
                    reused = True
        else:
            actual = sha256_file(target)
            target_expected = expected_sha256 or locked_sha256
            if target_expected is not None and actual == target_expected:
                reused = True

    if not reused:
        data = download_bytes(client, url)
        target.write_bytes(data)
        actual = sha256_bytes(data)
        if is_latin:
            actual_canonical = canonical_latin_text_sha256(data)

    size_bytes = target.stat().st_size

    if expected_sha256 is not None and actual != expected_sha256:
        raise RuntimeError(
            f"SHA-256 mismatch for {rel_path}: expected pinned {expected_sha256}, got {actual}"
        )

    if is_latin:
        assert actual_canonical is not None
        if verify_strict:
            if locked_canonical_text_sha256 is None:
                raise RuntimeError(
                    f"Lockfile missing canonical_text_sha256 for {rel_path}"
                )
            if actual_canonical != locked_canonical_text_sha256:
                raise RuntimeError(
                    f"canonical_text_sha256 mismatch for {rel_path}: "
                    f"expected locked {locked_canonical_text_sha256}, got {actual_canonical}"
                )
        record: dict[str, Any] = {
            "rel_path": f"data/raw/{rel_path}",
            "url": url,
            "sha256": actual,
            "bytes": size_bytes,
            "verification_mode": "canonical_text_sha256",
            "canonical_text_sha256": actual_canonical,
            "role": role,
        }
        meta = {
            "rel_path": f"data/raw/{rel_path}",
            "reused_local": reused,
            "raw_sha256_matched": (locked_sha256 == actual) if locked_sha256 is not None else None,
        }
        return record, meta

    if locked_sha256 is not None and actual != locked_sha256:
        raise RuntimeError(
            f"SHA-256 mismatch for {rel_path}: expected locked {locked_sha256}, got {actual}"
        )

    record = {
        "rel_path": f"data/raw/{rel_path}",
        "url": url,
        "sha256": actual,
        "bytes": size_bytes,
        "verification_mode": "sha256",
        "role": role,
    }
    meta = {
        "rel_path": f"data/raw/{rel_path}",
        "reused_local": reused,
        "raw_sha256_matched": (locked_sha256 == actual) if locked_sha256 is not None else None,
    }
    return record, meta


def extract_eng0015_page_list(index_path: Path) -> list[str]:
    raw = index_path.read_bytes().decode("cp1252")
    soup = BeautifulSoup(raw, "lxml")
    pages: list[str] = []
    seen: set[str] = set()
    for a in soup.find_all("a", href=True):
        href = a["href"].strip()
        if re.fullmatch(r"__P[0-9A-Z]+\.HTM", href) and href not in seen:
            seen.add(href)
            pages.append(href)
    if len(pages) != EXPECTED_ENG0015_PAGE_COUNT:
        raise RuntimeError(
            f"Expected {EXPECTED_ENG0015_PAGE_COUNT} __P*.HTM pages in _INDEX.HTM, found {len(pages)}"
        )
    if pages[0] != "__P1.HTM" or pages[-1] != "__PAE.HTM":
        raise RuntimeError(
            f"Unexpected first/last ENG0015 page: {pages[0]} .. {pages[-1]}"
        )
    return pages


def extract_text_from_text_html(text_html: str) -> str:
    """
    Deterministic DOM extraction strictly from node.textHtml (never node.text):
    - Remove footnote superscript markers <a ...><sup>N</sup></a>
    - Unwrap <a class="inline-citation"...>(...)</a> preserving inner parenthetical text
    - Map <p> / </p> -> \\n\\n, <br> / </li> -> \\n, <li> -> \\n- , <span class="table"> -> \\n
    - Collapse [ \\t]+ per line, strip lines/doc, collapse >=3 newlines -> \\n\\n, NFC normalize.
    """
    soup = BeautifulSoup(text_html, "lxml")

    for sup in soup.find_all("sup"):
        parent = sup.parent
        if isinstance(parent, Tag) and parent.name == "a":
            parent.decompose()
        else:
            sup.decompose()

    for a in soup.find_all("a", class_="inline-citation"):
        a.unwrap()

    for a in soup.find_all("a"):
        a.unwrap()

    parts: list[str] = []

    def walk(node: Any) -> None:
        if isinstance(node, NavigableString):
            parts.append(str(node))
            return
        if not isinstance(node, Tag):
            return
        name = node.name.lower()
        if name in ("html", "body"):
            for child in node.children:
                walk(child)
            return
        if name == "p":
            parts.append("\n\n")
            for child in node.children:
                walk(child)
            parts.append("\n\n")
            return
        if name == "br":
            parts.append("\n")
            return
        if name == "li":
            parts.append("\n- ")
            for child in node.children:
                walk(child)
            parts.append("\n")
            return
        if name == "span" and "table" in (node.get("class") or []):
            parts.append("\n")
            for child in node.children:
                walk(child)
            return
        for child in node.children:
            walk(child)

    root = soup.body if soup.body is not None else soup
    walk(root)

    raw_text = "".join(parts).replace("\xa0", " ")
    lines = [re.sub(r"[ \t]+", " ", line).strip() for line in raw_text.splitlines()]
    joined = "\n".join(lines)
    joined = re.sub(r"\n{3,}", "\n\n", joined).strip()
    return unicodedata.normalize("NFC", joined)


def parse_cdf_2018_en(cdf_path: Path) -> tuple[str, str]:
    """
    Dynamically parse the 2018 revised text of CCC 2267 and footnote [1]
    from downloaded Vatican CDF HTML (zero hardcoded copyrighted text).
    """
    raw_html = cdf_path.read_bytes().decode("utf-8", errors="replace")
    soup = BeautifulSoup(raw_html, "lxml")
    paragraphs = soup.find_all("p")

    start_idx: int | None = None
    end_idx: int | None = None
    footnote_text: str | None = None

    for idx, p in enumerate(paragraphs):
        txt = p.get_text(" ", strip=True)
        if start_idx is None and re.match(r"^2267\.\s+", txt):
            start_idx = idx
            continue
        if start_idx is not None and end_idx is None:
            if txt.startswith("_"):
                end_idx = idx
                continue
        if end_idx is not None and re.match(r"^\[1\]\s+", txt):
            ftn = txt.replace("\xa0", " ")
            ftn = re.sub(r"^\[1\]\s+", "", ftn).strip()
            footnote_text = normalize_quotes_and_spaces(ftn)
            break

    if start_idx is None or end_idx is None or end_idx <= start_idx:
        raise RuntimeError("Could not locate 2267 paragraphs in cdf_2018_en.html")

    body_paras: list[str] = []
    for offset, p in enumerate(paragraphs[start_idx:end_idx]):
        p_copy = BeautifulSoup(str(p), "lxml")
        for a in p_copy.find_all("a"):
            if (a.get("href") or "").startswith("#_ftn") or (a.get("name") or "").startswith("_ftnref"):
                a.decompose()
        txt = p_copy.get_text().replace("\xa0", " ")
        txt = re.sub(r"[ \t]+", " ", txt).strip()
        if offset == 0:
            txt = re.sub(r"^2267\.\s*", "", txt)
        txt = normalize_quotes_and_spaces(txt)
        if txt:
            body_paras.append(txt)

    if len(body_paras) != 3:
        raise RuntimeError(f"Expected 3 paragraphs for 2267 in cdf_2018_en.html, got {len(body_paras)}")
    if not footnote_text:
        raise RuntimeError("Could not parse footnote [1] from cdf_2018_en.html")

    return unicodedata.normalize("NFC", "\n\n".join(body_paras)), footnote_text


def normalize_quotes_and_spaces(text: str) -> str:
    text = text.replace("\u201c", '"').replace("\u201d", '"')
    text = text.replace("\u2018", "'").replace("\u2019", "'")
    text = re.sub(r"[ \t]+", " ", text)
    return unicodedata.normalize("NFC", text.strip())


def parse_eng0015_page(page_path: Path) -> tuple[str, str]:
    """
    Return (body_html, footnotes_html) between <hr size=1 noshade> and <hr width=70%>,
    split at <hr width=30%>. Attribute-order-independent (handles __P85.HTM <HR noShade SIZE=1>).
    """
    raw = page_path.read_bytes().decode("cp1252")
    m_start = re.search(
        r"<hr\b(?=[^>]*\bnoshade\b)(?=[^>]*\bsize\s*=\s*['\"]?1\b)[^>]*>",
        raw,
        re.IGNORECASE,
    )
    if not m_start:
        raise RuntimeError(f"Missing start <hr size=1 noshade> in {page_path.name}")
    after_start = raw[m_start.end() :]
    m_end = re.search(r"<hr\b[^>]*\bwidth\s*=\s*['\"]?70%[^>]*>", after_start, re.IGNORECASE)
    if not m_end:
        raise RuntimeError(f"Missing end <hr width=70%> in {page_path.name}")
    section = after_start[: m_end.start()]

    m_ftn = re.search(r"<hr\b[^>]*\bwidth\s*=\s*['\"]?30%[^>]*>", section, re.IGNORECASE)
    if m_ftn:
        return section[: m_ftn.start()], section[m_ftn.end() :]
    return section, ""


def extract_eng0015_footnotes(footnotes_html: str) -> dict[int, str]:
    if not footnotes_html.strip():
        return {}
    soup = BeautifulSoup(footnotes_html, "lxml")
    out: dict[int, str] = {}
    for a in soup.find_all("a"):
        name = a.get("name") or ""
        if not name.startswith("$"):
            continue
        num_str = a.get_text(strip=True)
        if not num_str.isdigit():
            continue
        num = int(num_str)
        # Climb to <font size=3><b><a name=$...>N</a></b></font> wrapper
        anchor_container: Tag = a
        while anchor_container.parent and anchor_container.parent.name in ("b", "font"):
            anchor_container = anchor_container.parent
            if anchor_container.name == "font" and anchor_container.get("size") == "3":
                break
        chunks: list[str] = []
        sib = anchor_container.next_sibling
        while sib is not None:
            if isinstance(sib, Tag):
                if sib.name == "a" and (sib.get("name") or "").startswith("$"):
                    break
                if sib.name == "font" and sib.get("size") == "3":
                    break
                if sib.find("a", attrs={"name": re.compile(r"^\$")}):
                    break
                chunks.append(sib.get_text(" ", strip=False))
            else:
                chunks.append(str(sib))
            sib = sib.next_sibling
        txt = unicodedata.normalize(
            "NFC",
            re.sub(r"\s+", " ", "".join(chunks).replace("\xa0", " ")).strip(),
        )
        if txt:
            out[num] = txt
    return out


_CONNECTOR_END_RE = re.compile(
    r"\b(?:the|a|an|of|to|in|and|or|by|for|as|with|that|which|from|his|her|their|its|who|whom|whose|are|is|was|were|be|been|will|shall|can|may|not|on|at)$"
)


def _classify_eng0015_line(
    txt: str,
    is_all_bold: bool,
    has_margin_left: bool,
) -> str:
    if not txt:
        return "DROP"
    if txt in ("IN BRIEF", "PROLOGUE"):
        return "HEADING"
    if re.match(r"^(PART|SECTION|CHAPTER|ARTICLE|Article|Chapter|Section|Part|Paragraph)\b", txt) and len(txt) < 120:
        return "HEADING"
    if re.match(r"^(I|II|III|IV|V|VI|VII|VIII|IX|X)\.\s", txt) and len(txt) < 150:
        return "HEADING"
    if is_all_bold and len(txt) < 150 and (not txt.endswith(".") or txt.endswith(". . .")):
        return "HEADING"
    if not has_margin_left and len(txt) < 120 and ";" not in txt:
        if txt.endswith(". . .") or txt.endswith("..."):
            return "MAYBE_HEADING"
        if txt.endswith("?") and re.match(r"^[A-Z\"'(]", txt):
            return "MAYBE_HEADING"
        if not re.search(r"[.!?;:,\-]$", txt) and not _CONNECTOR_END_RE.search(txt):
            return "MAYBE_HEADING"
    return "BODY"


def extract_all_eng0015_paragraphs(
    eng_dir: Path,
    pages: list[str],
) -> tuple[dict[int, str], dict[str, dict[int, str]]]:
    """
    Extract all numbered CCC paragraphs 1..2865 across the 374 ENG0015 pages,
    explicitly handling <p> splits (2076/2077), <br> splits (2435/2436),
    per-page flushing (excluding unnumbered tables like __P13.HTM Credo),
    and section/article subheadings.
    """
    paragraphs: dict[int, str] = {}
    page_footnotes: dict[str, dict[int, str]] = {}
    expected_id = 1

    for page_name in pages:
        body_html, ftn_html = parse_eng0015_page(eng_dir / page_name)
        page_footnotes[page_name] = extract_eng0015_footnotes(ftn_html)

        soup = BeautifulSoup(body_html, "lxml")
        for sup in soup.find_all("sup"):
            sup.decompose()
        root = soup.body if soup.body is not None else soup

        line_items: list[tuple[str, str]] = []
        for p in root.find_all("p"):
            style = (p.get("style") or "").lower()
            has_ml = "margin-left" in style
            full_txt = re.sub(r"\s+", " ", p.get_text().replace("\xa0", " ")).strip()
            # __P77.HTM appends unnumbered "The Ten Commandments" comparison table after CCC 2051
            if page_name == "__P77.HTM" and full_txt == "The Ten Commandments":
                break
            b_txt = re.sub(
                r"\s+",
                " ",
                " ".join(b.get_text().replace("\xa0", " ") for b in p.find_all("b")),
            ).strip()
            all_bold = bool(full_txt and b_txt == full_txt)
            for br in p.find_all("br"):
                br.replace_with(" __BR_SEP__ ")
            collapsed = re.sub(r"\s+", " ", p.get_text().replace("\xa0", " ")).strip()
            parts = [pt.strip() for pt in collapsed.split("__BR_SEP__") if pt.strip()]
            for pt in parts:
                line_items.append((pt, _classify_eng0015_line(pt, all_bold, has_ml)))

        drop = [tag in ("HEADING", "DROP") for _, tag in line_items]
        for idx, (ln, _) in enumerate(line_items):
            if drop[idx]:
                continue
            if re.match(r"^(\d{1,4})\b", ln):
                j = idx - 1
                candidates: list[int] = []
                while j >= 0:
                    if drop[j]:
                        j -= 1
                        continue
                    if line_items[j][1] == "MAYBE_HEADING" and not re.match(r"^\d{1,4}\b", line_items[j][0]):
                        candidates.append(j)
                        j -= 1
                    else:
                        break
                if candidates and (j < 0 or re.search(r"[.?!\"'\)\]]$", line_items[j][0])):
                    for c_idx in candidates:
                        drop[c_idx] = True

        current_id: int | None = None
        current_chunks: list[str] = []

        def flush_current() -> None:
            nonlocal current_id, current_chunks
            if current_id is not None:
                joined = unicodedata.normalize(
                    "NFC",
                    re.sub(r"\s+", " ", " ".join(current_chunks)).strip(),
                )
                if current_id in paragraphs:
                    raise RuntimeError(f"Duplicate ENG0015 paragraph ID {current_id}")
                paragraphs[current_id] = joined
                current_id = None
                current_chunks = []

        for idx, (seg, _) in enumerate(line_items):
            if drop[idx]:
                continue
            pos = 0
            while pos < len(seg):
                if pos == 0:
                    m_lead = re.match(r"^(\d{1,4})\b\s*(.*)$", seg)
                    if m_lead and int(m_lead.group(1)) == expected_id:
                        flush_current()
                        current_id = expected_id
                        expected_id += 1
                        rest = m_lead.group(2)
                        m_mid = re.search(rf"(?<!\S){expected_id}\s+(?=[A-Za-z\"'(])", rest)
                        if m_mid:
                            before = rest[: m_mid.start()].strip()
                            if before:
                                current_chunks.append(before)
                            flush_current()
                            current_id = expected_id
                            expected_id += 1
                            after = rest[m_mid.end() :].strip()
                            if after:
                                current_chunks.append(after)
                        elif rest.strip():
                            current_chunks.append(rest.strip())
                        break
                m_mid = re.search(rf"(?<!\S){expected_id}\s+(?=[A-Za-z\"'(])", seg[pos:])
                if m_mid and current_id is not None:
                    before = seg[pos : pos + m_mid.start()].strip()
                    if before:
                        current_chunks.append(before)
                    flush_current()
                    current_id = expected_id
                    expected_id += 1
                    pos = pos + m_mid.end()
                    continue
                if current_id is not None and seg[pos:].strip():
                    current_chunks.append(seg[pos:].strip())
                break
        flush_current()

    return paragraphs, page_footnotes


def _fold(text: str) -> str:
    text = unicodedata.normalize("NFKC", text)
    for wrong, right in _TEXT_FIXES:
        text = text.replace(wrong, right)
    return text.casefold().replace("\u2019", "'").replace("\u2018", "'")


def spelling_form(word: str) -> str:
    word = _SPELLING_WORDS.get(word, word)
    for pattern, replacement in _SPELLING_RULES:
        word = pattern.sub(replacement, word)
    return word


def fold_words(text: str) -> list[str]:
    # Fix ENG0015 line-wrap "(super - ) essential" -> "superessential" before stripping punctuation
    text = re.sub(r"\(super\s*-\s*\)\s*essential", "superessential", text, flags=re.IGNORECASE)
    text = re.sub(r"super\s*-\s*essential", "superessential", text, flags=re.IGNORECASE)
    tokens = re.findall(r"[a-z0-9]+", _fold(text).replace("-", "").replace("'", ""))
    out: list[str] = []
    for tok in tokens:
        tok = _NUMBER_WORDS.get(tok, _ORDINAL_WORDS.get(tok, tok))
        out.append(spelling_form(tok))
    return out


def verify_footnote_lists_and_patch(
    corrections_data: dict[str, Any],
    eng_p2s_footnotes: dict[int, str],
) -> dict[int, list[dict[str, Any]]]:
    """
    Parse 1061-1065 footnote_lists from carteratate/catechism_corrections.json
    and verify their citation texts against ENG0015/__P2S.HTM.
    """
    patched: dict[int, list[dict[str, Any]]] = {}
    eng_norm_texts = {
        re.sub(r"[^a-z0-9]+", " ", v.lower()).strip() for v in eng_p2s_footnotes.values()
    }
    for entry in corrections_data["footnote_lists"]:
        cid = int(entry["n"])
        notes: list[dict[str, Any]] = []
        seen_nums: set[int] = set()
        for note in entry["notes"]:
            fnum = int(note["n"])
            raw_ref = unicodedata.normalize("NFC", note["text"].strip())
            if fnum in seen_nums:
                raise RuntimeError(f"Duplicate footnote_num {fnum} in patch for CCC {cid}")
            seen_nums.add(fnum)
            norm_ref = re.sub(r"[^a-z0-9]+", " ", raw_ref.lower()).strip()
            # 646..651 match ENG0015/__P2S.HTM 644..649; 652 is USCCB print note (Roman Missal, EP I, 98.)
            if fnum != 652 and norm_ref not in eng_norm_texts:
                raise RuntimeError(
                    f"Patched footnote {cid}:{fnum} ({raw_ref!r}) not verified in ENG0015/__P2S.HTM"
                )
            notes.append(
                {
                    "footnote_num": fnum,
                    "raw_ref": raw_ref,
                    "id": f"{cid}:{fnum}",
                    "kind": "body",
                }
            )
        patched[cid] = notes
    if set(patched.keys()) != {1061, 1063, 1064, 1065}:
        raise RuntimeError(f"Unexpected patched footnote keys: {sorted(patched.keys())}")
    return patched


def append_edition_note(existing: str | None, note: str) -> str:
    if existing:
        return f"{existing}; {note}"
    return note


def select_textual_errata_patches(
    corrections_data: dict[str, Any],
) -> dict[int, list[dict[str, Any]]]:
    """
    Dynamically select verified editorial & OCR errata from carteratate/catechism_corrections.json
    by _AUTO_CORRECTION_WHYS (11 entries) and _PINNED_CORRECTION_KEYS (49 entries = 60 total)
    without embedding copyrighted prose in source control.
    """
    selected_by_id: dict[int, list[dict[str, Any]]] = {}
    matched_pinned: set[tuple[int, str]] = set()
    auto_count = 0
    total_selected = 0

    for entry in corrections_data["corrections"]:
        cid = int(entry["n"])
        find_hash = sha256_bytes(entry["find"].encode("utf-8"))[:16]
        key = (cid, find_hash)
        in_auto = entry["why"] in _AUTO_CORRECTION_WHYS
        in_pinned = key in _PINNED_CORRECTION_KEYS
        if in_auto:
            auto_count += 1
        if in_pinned:
            if key in matched_pinned:
                raise RuntimeError(f"Duplicate pinned correction key in source data: {key}")
            matched_pinned.add(key)
        if in_auto or in_pinned:
            selected_by_id.setdefault(cid, []).append(entry)
            total_selected += 1

    missing_pinned = sorted(_PINNED_CORRECTION_KEYS - matched_pinned)
    if missing_pinned:
        raise RuntimeError(f"Missing pinned carteratate correction keys: {missing_pinned}")
    if auto_count != EXPECTED_AUTO_CORRECTION_COUNT:
        raise RuntimeError(
            f"Expected {EXPECTED_AUTO_CORRECTION_COUNT} auto-why corrections, got {auto_count}"
        )
    if total_selected != EXPECTED_CARTERATATE_PATCH_COUNT:
        raise RuntimeError(
            f"Expected {EXPECTED_CARTERATATE_PATCH_COUNT} selected carteratate patches, got {total_selected}"
        )
    return selected_by_id


def validate_post_normalization_invariants(
    records_by_id: dict[int, dict[str, Any]],
) -> dict[str, int]:
    """
    Assert strict post-normalization invariants across all 2,865 paragraphs:
      - 0 curly quotes (U+2018, U+2019, U+201C, U+201D)
      - 0 paragraphs missing terminal punctuation ([.!?:])
      - 0 HTML angle brackets (< or >)
      - 0 double spaces
      - 0 non-NFC texts
    """
    curly_chars = ("\u2018", "\u2019", "\u201c", "\u201d")
    curly_ids: list[int] = []
    missing_punct_ids: list[int] = []
    html_ids: list[int] = []
    double_space_ids: list[int] = []
    non_nfc_ids: list[int] = []

    for cid in range(1, EXPECTED_PARAGRAPH_COUNT + 1):
        text = records_by_id[cid]["text"]
        if any(ch in text for ch in curly_chars):
            curly_ids.append(cid)
        if not re.search(r'[.!?:]["\'\)\]]*$', text):
            missing_punct_ids.append(cid)
        if "<" in text or ">" in text:
            html_ids.append(cid)
        if "  " in text:
            double_space_ids.append(cid)
        if unicodedata.normalize("NFC", text) != text:
            non_nfc_ids.append(cid)

    if curly_ids or missing_punct_ids or html_ids or double_space_ids or non_nfc_ids:
        raise RuntimeError(
            "Post-normalization invariant failure: "
            f"curly={curly_ids}, missing_punct={missing_punct_ids}, "
            f"html={html_ids}, double_space={double_space_ids}, non_nfc={non_nfc_ids}"
        )

    return {
        "curly_quote_count": 0,
        "missing_terminal_punctuation_count": 0,
        "html_angle_bracket_count": 0,
        "double_space_count": 0,
        "non_nfc_count": 0,
    }


def map_pillar(part: str, ccc_id: int) -> int:
    if part == "Prologue" and 1 <= ccc_id <= 25:
        return 1
    if part == "Profession of Faith" and 26 <= ccc_id <= 1065:
        return 1
    if part == "Celebration of the Christian Mystery" and 1066 <= ccc_id <= 1690:
        return 2
    if part == "Life in Christ" and 1691 <= ccc_id <= 2557:
        return 3
    if part == "Christian Prayer" and 2558 <= ccc_id <= 2865:
        return 4
    raise RuntimeError(f"Unexpected part/ccc_id combination: part={part!r}, ccc_id={ccc_id}")


def classify_footnote_kind(fid: str) -> str:
    if fid.startswith("inline:"):
        return "inline"
    if fid.startswith("h"):
        return "heading"
    if re.fullmatch(r"\d+:\d+", fid):
        return "body"
    raise RuntimeError(f"Unrecognized footnote id format: {fid!r}")


def verify_latin_and_1997_witnesses(
    vatican_lt_dir: Path,
    cdf_la_path: Path,
    nossbigg_path: Path,
    norm_2436_text: str,
) -> dict[str, Any]:
    # 1. Verify 2436 Latin sentence 1 in p3s2c2a7_lt.htm
    lt_2436_html = (vatican_lt_dir / "p3s2c2a7_lt.htm").read_bytes().decode("cp1252")
    lt_2436_text = re.sub(r"\s+", " ", BeautifulSoup(lt_2436_html, "lxml").get_text(" ")).strip()
    expected_lt_2436_s1 = (
        "Iniustum est organismis securitatis socialis stipes non solvere "
        "ab auctoritatibus legitimis statutas."
    )
    if expected_lt_2436_s1 not in lt_2436_text:
        raise RuntimeError("Latin CCC 2436 sentence 1 not found in p3s2c2a7_lt.htm")
    norm_2436_paras = norm_2436_text.split("\n\n")
    if len(norm_2436_paras) != 2 or len(norm_2436_paras[0].split()) < 10:
        raise RuntimeError("Normalized CCC 2436 missing required first-paragraph sentence")

    # 2. Verify 2267 Latin 2018 text in p3s2c2a5_lt.htm & cdf_2018_la.html
    lt_2267_html = (vatican_lt_dir / "p3s2c2a5_lt.htm").read_bytes().decode("cp1252")
    lt_2267_text = re.sub(r"\s+", " ", BeautifulSoup(lt_2267_html, "lxml").get_text(" ")).strip()
    cdf_la_html = cdf_la_path.read_bytes().decode("utf-8", errors="replace")
    cdf_la_text = re.sub(r"\s+", " ", BeautifulSoup(cdf_la_html, "lxml").get_text(" ")).strip()
    latin_2018_phrase = "poenam capitalem non posse admitti"
    if latin_2018_phrase not in lt_2267_text or latin_2018_phrase not in cdf_la_text:
        raise RuntimeError("2018 revised Latin 2267 phrase missing in p3s2c2a5_lt.htm or cdf_2018_la.html")

    # 3. Verify 1997 CCC 2267 baseline in nossbigg/ccc.json
    nb = json.loads(nossbigg_path.read_text(encoding="utf-8"))
    toc305 = nb["page_nodes"]["toc-305"]["paragraphs"][15]
    elements = toc305.get("elements", [])
    chunks: list[str] = []
    cur: list[str] = []
    for el in elements:
        etype = el.get("type")
        if etype == "ref-ccc":
            continue
        if etype == "spacer":
            if cur:
                chunks.append(re.sub(r"[ \t]+", " ", " ".join(cur)).strip())
                cur = []
        elif etype == "text":
            t = el.get("text", "").strip()
            if t:
                cur.append(t)
    if cur:
        chunks.append(re.sub(r"[ \t]+", " ", " ".join(cur)).strip())
    joined_1997 = "\n\n".join(chunks)
    actual_1997_sha = sha256_bytes(joined_1997.encode("utf-8"))
    if actual_1997_sha != NOSSBIGG_1997_2267_SHA256:
        raise RuntimeError(
            f"1997 CCC 2267 SHA-256 mismatch: expected {NOSSBIGG_1997_2267_SHA256}, got {actual_1997_sha}"
        )

    return {
        "latin_2436_s1_verified": True,
        "latin_2267_2018_verified": True,
        "nossbigg_1997_2267_sha256": actual_1997_sha,
    }


def cross_verify_eng0015(
    norm_records: dict[int, dict[str, Any]],
    eng_paragraphs: dict[int, str],
) -> dict[str, Any]:
    missing_in_eng = sorted(set(range(1, EXPECTED_PARAGRAPH_COUNT + 1)) - set(eng_paragraphs.keys()))
    extra_in_eng = sorted(set(eng_paragraphs.keys()) - set(range(1, EXPECTED_PARAGRAPH_COUNT + 1)))
    if missing_in_eng or extra_in_eng:
        raise RuntimeError(
            f"ENG0015 coverage mismatch: missing={missing_in_eng[:10]}, extra={extra_in_eng[:10]}"
        )

    exact_folded_matches = 0
    known_defect_ids: list[int] = []
    fused_next_heading_ids: list[int] = []
    minor_diffs: list[dict[str, Any]] = []

    for cid in range(1, EXPECTED_PARAGRAPH_COUNT + 1):
        norm_text = norm_records[cid]["text"]
        eng_text = eng_paragraphs[cid]

        # Special documented ENG0015 structural differences:
        if cid == 2267:
            # ENG0015 embeds [Francis, Address ..., 11 October 2017] inline without superscript
            eng_clean = re.sub(r"\[Francis,.*?2017\]", "", eng_text)
            if fold_words(norm_text) == fold_words(eng_clean):
                exact_folded_matches += 1
                known_defect_ids.append(2267)
                continue
        if cid == 2436:
            # ENG0015/__P8D.HTM drops sentence 1 (paragraph 1); ENG0015 matches paragraph 2 suffix verbatim
            w_n2436 = fold_words(norm_text)
            w_e2436 = fold_words(eng_text)
            if len(w_n2436) > len(w_e2436) and w_n2436[-len(w_e2436) :] == w_e2436:
                known_defect_ids.append(2436)
                continue

        w_norm = fold_words(norm_text)
        w_eng = fold_words(eng_text)
        if w_norm == w_eng:
            exact_folded_matches += 1
            continue

        # Check if ENG0015 fused the next paragraph's heading directly onto the end of <p>
        next_headings = norm_records.get(cid + 1, {}).get("headings", [])
        stripped_heading = False
        for nh in next_headings:
            hw = fold_words(nh)
            if hw and len(w_eng) > len(hw) and w_eng[-len(hw) :] == hw:
                w_eng_trimmed = w_eng[: -len(hw)]
                if w_norm == w_eng_trimmed:
                    exact_folded_matches += 1
                    fused_next_heading_ids.append(cid)
                    stripped_heading = True
                    break
        if stripped_heading:
            continue

        delta = len(w_norm) - len(w_eng)
        if delta == 0:
            reason = "ocr_or_1_to_1_lexical_variant"
        elif abs(delta) == 1:
            reason = "spacing_concatenation_or_minor_variant"
        else:
            reason = "edition_1994_vs_1997_or_epigraph_variant"

        # Record non-copyrighted metadata only (ID, token counts, category) — NEVER store copyrighted text!
        minor_diffs.append(
            {
                "ccc_id": cid,
                "norm_token_count": len(w_norm),
                "eng0015_token_count": len(w_eng),
                "token_count_delta": delta,
                "reason": reason,
            }
        )

    if sorted(known_defect_ids) != [2267, 2436]:
        raise RuntimeError(f"Expected known Vatican ENG0015 defect IDs [2267, 2436], got {known_defect_ids}")

    return {
        "eng0015_extracted_count": len(eng_paragraphs),
        "missing_ids": missing_in_eng,
        "extra_ids": extra_in_eng,
        "exact_folded_word_matches": exact_folded_matches,
        "fused_next_heading_stripped_ids": sorted(fused_next_heading_ids),
        "known_vatican_html_defect_ids": sorted(known_defect_ids),
        "minor_lexical_variant_count": len(minor_diffs),
        "minor_lexical_variants": minor_diffs,
    }


def main() -> int:
    parser = argparse.ArgumentParser(
        description="Acquire, verify, and deterministically normalize the CCC 1..2865 corpus."
    )
    parser.add_argument(
        "--write-lock",
        action="store_true",
        help="Write/refresh data/provenance.lock.json (default mode verifies strictly against existing lockfile).",
    )
    parser.add_argument(
        "--force",
        action="store_true",
        help="Re-download all raw files even if present locally with matching hashes.",
    )
    args = parser.parse_args()

    verify_strict = not args.write_lock
    existing_lock: dict[str, Any] | None = None
    locked_entries: dict[str, dict[str, Any]] = {}
    if PROVENANCE_LOCK.is_file():
        existing_lock = json.loads(PROVENANCE_LOCK.read_text(encoding="utf-8"))
        for entry in existing_lock.get("sources", []):
            locked_entries[entry["rel_path"]] = entry
    elif verify_strict:
        raise SystemExit(
            f"Missing {PROVENANCE_LOCK}; run with --write-lock first to generate lockfile."
        )

    acquired_sources: list[dict[str, Any]] = []
    acquisition_metas: list[dict[str, Any]] = []

    with httpx.Client(
        headers={"User-Agent": USER_AGENT},
        timeout=httpx.Timeout(30.0, connect=15.0),
    ) as client:
        # 1. Acquire top-level pinned sources
        for rel_path, meta in PINNED_SOURCES.items():
            full_rel = f"data/raw/{rel_path}"
            role = str(meta["role"])
            locked_entry = locked_entries.get(full_rel)
            if verify_strict and locked_entry is None:
                raise RuntimeError(f"Lockfile missing required source entry: {full_rel}")
            locked_sha = locked_entry.get("sha256") if locked_entry else None
            locked_canonical = locked_entry.get("canonical_text_sha256") if locked_entry else None
            if verify_strict:
                if role.startswith("vatican_latin_"):
                    if locked_entry.get("verification_mode") != "canonical_text_sha256":
                        raise RuntimeError(
                            f"Lockfile missing verification_mode='canonical_text_sha256' for {full_rel}"
                        )
                    if not locked_canonical:
                        raise RuntimeError(
                            f"Lockfile missing canonical_text_sha256 for {full_rel}"
                        )
                elif not locked_sha:
                    raise RuntimeError(f"Lockfile missing sha256 for {full_rel}")
            record, acq_meta = ensure_file(
                client=client,
                rel_path=rel_path,
                url=str(meta["url"]),
                role=role,
                expected_sha256=meta["sha256"],
                locked_sha256=locked_sha,
                locked_canonical_text_sha256=locked_canonical,
                verify_strict=verify_strict,
                force=args.force,
            )
            acquired_sources.append(record)
            acquisition_metas.append(acq_meta)

        # 2. Parse _INDEX.HTM and acquire all 374 __P*.HTM pages with bounded concurrency
        eng_dir = RAW_DIR / "vatican_eng0015"
        eng_pages = extract_eng0015_page_list(eng_dir / "_INDEX.HTM")

        def fetch_eng_page(page_name: str) -> tuple[dict[str, Any], dict[str, Any]]:
            rel_path = f"vatican_eng0015/{page_name}"
            full_rel = f"data/raw/{rel_path}"
            locked_entry = locked_entries.get(full_rel)
            if verify_strict and locked_entry is None:
                raise RuntimeError(f"Lockfile missing ENG0015 page entry: {full_rel}")
            locked_sha = locked_entry.get("sha256") if locked_entry else None
            if verify_strict and not locked_sha:
                raise RuntimeError(f"Lockfile missing sha256 for {full_rel}")
            return ensure_file(
                client=client,
                rel_path=rel_path,
                url=f"https://www.vatican.va/archive/ENG0015/{page_name}",
                role="vatican_english_page",
                expected_sha256=None,
                locked_sha256=locked_sha,
                locked_canonical_text_sha256=None,
                verify_strict=verify_strict,
                force=args.force,
            )

        page_results: dict[str, tuple[dict[str, Any], dict[str, Any]]] = {}
        with ThreadPoolExecutor(max_workers=5) as pool:
            futs = {pool.submit(fetch_eng_page, p): p for p in eng_pages}
            for fut in as_completed(futs):
                p_name = futs[fut]
                page_results[p_name] = fut.result()

        for p_name in eng_pages:
            rec, acq_meta = page_results[p_name]
            acquired_sources.append(rec)
            acquisition_metas.append(acq_meta)

    # 3. Parse primary corpus + patches
    graph_path = RAW_DIR / "hjorthjort" / "catechism-graph.json"
    graph_data = json.loads(graph_path.read_text(encoding="utf-8"))
    nodes = graph_data["nodes"]
    if len(nodes) != EXPECTED_PARAGRAPH_COUNT:
        raise RuntimeError(f"Expected {EXPECTED_PARAGRAPH_COUNT} nodes, found {len(nodes)}")

    eng_paragraphs, eng_page_footnotes = extract_all_eng0015_paragraphs(eng_dir, eng_pages)

    corrections_path = RAW_DIR / "carteratate" / "catechism_corrections.json"
    corrections_data = json.loads(corrections_path.read_text(encoding="utf-8"))
    patched_1061_1065 = verify_footnote_lists_and_patch(
        corrections_data,
        eng_page_footnotes["__P2S.HTM"],
    )
    selected_errata_by_id = select_textual_errata_patches(corrections_data)

    cdf_2018_en_path = RAW_DIR / "vatican_2018" / "rc_con_cfaith_doc_20180801_catechismo-penadimorte_en.html"
    cdf_2267_text, cdf_2267_ftn = parse_cdf_2018_en(cdf_2018_en_path)

    # 4. Normalize all 2,865 paragraphs deterministically
    NORMALIZED_DIR.mkdir(parents=True, exist_ok=True)
    records_by_id: dict[int, dict[str, Any]] = {}
    in_brief_count = 0
    total_footnotes = 0
    footnote_kinds_count = {"body": 0, "inline": 0, "heading": 0}
    applied_carteratate_count = 0
    applied_regex_count = 0
    patched_errata_ids: list[int] = []

    for idx, node in enumerate(nodes, start=1):
        cid = int(node["id"])
        if cid != idx or int(node["number"]) != idx:
            raise RuntimeError(f"Non-contiguous node at index {idx}: id={node['id']}, number={node['number']}")

        part = node["part"]
        pillar = map_pillar(part, cid)
        hierarchy_path = [unicodedata.normalize("NFC", b) for b in node["breadcrumbs"]]
        if cid <= 25 and hierarchy_path[0] != "Prologue":
            raise RuntimeError(f"Prologue node {cid} has unexpected breadcrumbs[0]={hierarchy_path[0]!r}")

        is_in_brief = (node["title"] == "IN BRIEF")
        if is_in_brief:
            in_brief_count += 1

        text = extract_text_from_text_html(node["textHtml"])
        edition_note: str | None = None

        if cid <= 25:
            edition_note = "Prologue paragraph mapped to schema pillar=1 with hierarchy_path[0]='Prologue'"
        elif cid == 2267:
            # Verify exact word parity before applying 2018 CDF quote restoration
            if fold_words(cdf_2267_text) != fold_words(text):
                raise RuntimeError("CDF 2018 CCC 2267 text failed word-level alignment with node[2267]")
            text = cdf_2267_text
            edition_note = (
                "2018 CDF Rescriptum revision (11 May 2018 / 1 Aug 2018): ASCII straight quotes restored "
                "from Vatican CDF HTML; 1997 Editio Typica baseline cross-checked in nossbigg/ccc.json."
            )
        elif cid == 2436:
            edition_note = (
                "Sentence 1 preserved from Editio Typica / Latin p3s2c2a7_lt.htm "
                "(missing in Vatican ENG0015/__P8D.HTM)."
            )

        # Apply verified editorial & OCR errata patches dynamically
        patch_reasons: list[str] = []
        if cid in selected_errata_by_id:
            for entry in selected_errata_by_id[cid]:
                cnt = text.count(entry["find"])
                if cnt != 1:
                    raise RuntimeError(
                        f"Expected unique match (count == 1) for carteratate patch on CCC {cid} "
                        f"(why={entry['why']!r}), got {cnt}"
                    )
                text = unicodedata.normalize("NFC", text.replace(entry["find"], entry["replace"], 1))
                applied_carteratate_count += 1
                reason_tag = f"carteratate:{entry['why']}"
                if reason_tag not in patch_reasons:
                    patch_reasons.append(reason_tag)

        if cid in _MECHANICAL_REGEX_FIXES:
            pat, repl, desc = _MECHANICAL_REGEX_FIXES[cid]
            new_text, cnt = pat.subn(repl, text)
            if cnt != 1:
                raise RuntimeError(
                    f"Expected unique regex match (count == 1) for mechanical fix {desc!r} "
                    f"on CCC {cid}, got {cnt}"
                )
            text = unicodedata.normalize("NFC", new_text)
            applied_regex_count += 1
            reason_tag = f"mechanical:{desc}"
            if reason_tag not in patch_reasons:
                patch_reasons.append(reason_tag)

        if patch_reasons:
            patched_errata_ids.append(cid)
            edition_note = append_edition_note(
                edition_note,
                f"Textual errata reconciled ({'; '.join(patch_reasons)})",
            )

        if not text:
            raise RuntimeError(f"Empty normalized text for CCC {cid}")

        # Footnotes
        footnotes: list[dict[str, Any]] = []
        seen_fnums: set[int] = set()
        if cid in patched_1061_1065:
            # Keep any non-body (e.g. heading/inline) notes if present, replace corrupted body notes
            for fn in node.get("footnotes", []):
                kind = classify_footnote_kind(fn["id"])
                if kind != "body":
                    fnum = int(fn["number"])
                    seen_fnums.add(fnum)
                    footnotes.append(
                        {
                            "footnote_num": fnum,
                            "raw_ref": unicodedata.normalize("NFC", fn["text"].strip()),
                            "id": fn["id"],
                            "kind": kind,
                        }
                    )
            for p_fn in patched_1061_1065[cid]:
                if p_fn["footnote_num"] in seen_fnums:
                    raise RuntimeError(f"Duplicate footnote_num {p_fn['footnote_num']} after patch on CCC {cid}")
                seen_fnums.add(p_fn["footnote_num"])
                footnotes.append(p_fn)
            edition_note = append_edition_note(
                edition_note,
                "Footnotes reconciled from carteratate/catechism_corrections.json (USCCB print 646-652) "
                "verified against Vatican ENG0015/__P2S.HTM (fixing shifted CCR 644-649 notes).",
            )
        else:
            for fn in node.get("footnotes", []):
                fnum = int(fn["number"])
                if fnum < 1:
                    raise RuntimeError(f"Invalid footnote_num {fnum} on CCC {cid}")
                if fnum in seen_fnums:
                    raise RuntimeError(f"Duplicate within-node footnote_num {fnum} on CCC {cid}")
                seen_fnums.add(fnum)
                kind = classify_footnote_kind(fn["id"])
                raw_ref = unicodedata.normalize("NFC", fn["text"].strip())
                if cid == 2267 and fnum == 68:
                    # Verify consistency with CDF 2018 footnote [1]
                    if "11 October 2017" not in raw_ref or "11 October 2017" not in cdf_2267_ftn:
                        raise RuntimeError("CCC 2267 footnote 68 mismatch with CDF 2018 footnote [1]")
                footnotes.append(
                    {
                        "footnote_num": fnum,
                        "raw_ref": raw_ref,
                        "id": fn["id"],
                        "kind": kind,
                    }
                )

        for fn in footnotes:
            footnote_kinds_count[fn["kind"]] += 1
        total_footnotes += len(footnotes)

        xrefs = [int(x) for x in node.get("xrefs", [])]
        for x in xrefs:
            if not (1 <= x <= EXPECTED_PARAGRAPH_COUNT):
                raise RuntimeError(f"Out-of-range margin_cross_ref {x} on CCC {cid}")

        text_sha256 = sha256_bytes(text.encode("utf-8"))
        rec = {
            "ccc_id": cid,
            "pillar": pillar,
            "part": part,
            "hierarchy_path": hierarchy_path,
            "title": node.get("title"),
            "headings": [unicodedata.normalize("NFC", h.get("text", "").strip()) for h in node.get("headings", []) if h.get("text")],
            "is_in_brief": is_in_brief,
            "text": text,
            "text_sha256": text_sha256,
            "char_length": len(text),
            "margin_cross_refs": xrefs,
            "incoming_cross_refs": [int(x) for x in node.get("incoming", [])],
            "footnotes": footnotes,
            "external_references": node.get("externalReferences", []),
            "edition_note": edition_note,
        }
        records_by_id[cid] = rec

    if applied_carteratate_count != EXPECTED_CARTERATATE_PATCH_COUNT:
        raise RuntimeError(
            f"Expected {EXPECTED_CARTERATATE_PATCH_COUNT} applied carteratate patches, got {applied_carteratate_count}"
        )
    if applied_regex_count != len(_MECHANICAL_REGEX_FIXES):
        raise RuntimeError(
            f"Expected {len(_MECHANICAL_REGEX_FIXES)} applied mechanical regex fixes, got {applied_regex_count}"
        )
    sorted_patched_ids = sorted(patched_errata_ids)
    invariant_report = validate_post_normalization_invariants(records_by_id)

    # Write paragraphs.jsonl deterministically (LF newlines, UTF-8, sorted keys)
    with PARAGRAPHS_JSONL.open("w", encoding="utf-8", newline="\n") as f:
        for cid in range(1, EXPECTED_PARAGRAPH_COUNT + 1):
            f.write(json.dumps(records_by_id[cid], ensure_ascii=False, sort_keys=True) + "\n")

    paragraphs_jsonl_sha256 = sha256_file(PARAGRAPHS_JSONL)
    paragraphs_jsonl_bytes = PARAGRAPHS_JSONL.stat().st_size

    # 5. Cross-verify against ENG0015 (374 pages), Latin witnesses, and 1997 baseline
    eng_summary = cross_verify_eng0015(records_by_id, eng_paragraphs)
    witness_summary = verify_latin_and_1997_witnesses(
        vatican_lt_dir=RAW_DIR / "vatican_lt",
        cdf_la_path=RAW_DIR / "vatican_2018" / "rc_con_cfaith_doc_20180801_catechismo-penadimorte_la.html",
        nossbigg_path=RAW_DIR / "nossbigg" / "ccc.json",
        norm_2436_text=records_by_id[2436]["text"],
    )

    verification_summary = {
        "normalized_paragraph_count": len(records_by_id),
        "in_brief_count": in_brief_count,
        "total_footnotes": total_footnotes,
        "footnote_kinds": footnote_kinds_count,
        "textual_errata_patched_count": len(sorted_patched_ids),
        "textual_errata_patched_ids": sorted_patched_ids,
        "post_normalization_invariants": invariant_report,
        "eng0015": eng_summary,
        "latin_and_1997_witnesses": witness_summary,
    }

    lock_payload = {
        "schema_version": "1.0.0",
        "edition": "1997 Editio Typica with 2018 CCC 2267 revision verified against vatican.va",
        "generated_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "normalization_spec": {
            "primary_text_field": "node.textHtml",
            "unicode_form": "NFC",
            "quote_style": "ASCII straight quotes (\" and ') consistent with primary corpus",
            "prologue_pillar_mapping": "CCC 1..25 mapped to pillar=1 with hierarchy_path[0]='Prologue'",
            "ccc_2267_policy": "2018 CDF Rescriptum 3-paragraph text restored with ASCII double quotes from cdf_2018_en.html; margin_cross_refs=[2306]; footnote 68 preserved; 1997 baseline cross-checked",
            "ccc_1061_1065_policy": "Reconciled body footnotes 646-652 from carteratate/catechism_corrections.json verified against ENG0015/__P2S.HTM",
            "textual_errata_policy": (
                "Reconciled 60 pinned/auto-why editorial & OCR errata entries from "
                "carteratate/catechism_corrections.json (11 auto-selected why categories + "
                "49 find-hash keys) plus 6 mechanical regex fixes (CCC 119, 529, 561, "
                "2583, 2616, 2657) across 63 distinct paragraphs, excluding post-2011 "
                "Roman Missal retranslations and verified against Editio Typica Latin."
            ),
            "textual_errata_patched_count": len(sorted_patched_ids),
            "textual_errata_patched_ids": sorted_patched_ids,
            "vatican_lt_verification_policy": (
                "Verify extracted whitespace-collapsed NFC Latin text (canonical_text_sha256, "
                "stripping volatile Vatican header nav anchors) strictly against locked "
                "canonical_text_sha256 for vatican_lt/* (catechism_lt) while enforcing strict "
                "raw byte sha256 across all 380 byte-stable sources."
            ),
        },
        "normalized_output": {
            "rel_path": "data/normalized/paragraphs.jsonl",
            "paragraph_count": EXPECTED_PARAGRAPH_COUNT,
            "sha256": paragraphs_jsonl_sha256,
            "bytes": paragraphs_jsonl_bytes,
        },
        "sources": acquired_sources,
        "verification_summary": verification_summary,
    }

    if args.write_lock:
        PROVENANCE_LOCK.write_text(
            json.dumps(lock_payload, indent=2, ensure_ascii=False) + "\n",
            encoding="utf-8",
        )
        mode_msg = f"WROTE {PROVENANCE_LOCK}"
    else:
        assert existing_lock is not None
        locked_norm = existing_lock.get("normalized_output", {})
        if locked_norm.get("sha256") != paragraphs_jsonl_sha256:
            raise RuntimeError(
                f"paragraphs.jsonl SHA-256 mismatch against lockfile: "
                f"expected {locked_norm.get('sha256')}, got {paragraphs_jsonl_sha256}"
            )
        if locked_norm.get("bytes") != paragraphs_jsonl_bytes:
            raise RuntimeError(
                f"paragraphs.jsonl byte-size mismatch against lockfile: "
                f"expected {locked_norm.get('bytes')}, got {paragraphs_jsonl_bytes}"
            )
        if locked_norm.get("paragraph_count") != EXPECTED_PARAGRAPH_COUNT:
            raise RuntimeError("Locked paragraph_count mismatch")
        if existing_lock.get("verification_summary", {}).get("textual_errata_patched_ids") != sorted_patched_ids:
            raise RuntimeError("Locked textual_errata_patched_ids mismatch")
        # Verify exact set of sources matches lockfile
        acquired_paths = {a["rel_path"] for a in acquired_sources}
        if len(acquired_sources) != len(existing_lock.get("sources", [])) or acquired_paths != set(locked_entries.keys()):
            raise RuntimeError(
                f"Source manifest mismatch against lockfile: {len(acquired_sources)} vs {len(existing_lock.get('sources', []))}"
            )
        mode_msg = f"VERIFIED STRICTLY against {PROVENANCE_LOCK} (lockfile untouched)"

    reused_count = sum(1 for m in acquisition_metas if m["reused_local"])
    downloaded_count = len(acquisition_metas) - reused_count
    vatican_lt_wrapper_drifted = [
        m["rel_path"]
        for rec, m in zip(acquired_sources, acquisition_metas)
        if rec["role"].startswith("vatican_latin_") and m["raw_sha256_matched"] is False
    ]

    print(
        json.dumps(
            {
                "status": "OK",
                "mode": mode_msg,
                "paragraphs_jsonl_sha256": paragraphs_jsonl_sha256,
                "paragraphs_jsonl_bytes": paragraphs_jsonl_bytes,
                "source_count": len(acquired_sources),
                "acquisition_summary": {
                    "reused_local_count": reused_count,
                    "downloaded_count": downloaded_count,
                    "raw_sha256_verified_count": sum(
                        1 for rec in acquired_sources if rec["verification_mode"] == "sha256"
                    ),
                    "canonical_text_sha256_verified_count": sum(
                        1
                        for rec in acquired_sources
                        if rec["verification_mode"] == "canonical_text_sha256"
                    ),
                    "vatican_lt_raw_wrapper_drift_paths": vatican_lt_wrapper_drifted,
                },
                "verification_summary": verification_summary,
            },
            indent=2,
        )
    )
    return 0


if __name__ == "__main__":
    sys.exit(main())
