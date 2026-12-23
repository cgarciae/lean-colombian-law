#!/usr/bin/env python3
"""
Scrape and structurally parse official Colombian national legislation from the
Secretaría del Senado de la República (http://www.secretariasenado.gov.co/senado/basedoc/).

Crawls:
  - Curated core corpus (1991 Constitution, active National Codes, National Estatutos,
    and landmark 1992-2026 laws with canonical slugs)
  - 100% of Active Códigos y Estatutos Nacionales (arbol/7831.html)
  - 100% of Leyes Estatutarias (arbol/7640.html)
  - 100% of Leyes Orgánicas (arbol/7729.html)
  - 100% of Actos Legislativos — constitutional reforms (arbol/16380.html)
  - 100% of National Laws enacted in configurable years (default: 2024-2026;
    pass --years 1992-2026 to crawl the full chronological archive)

Outputs ONLY structural metadata & citation graphs (no redistribution of editorial notes):
  - data/laws.csv
  - data/units.csv
  - data/references.csv
  - data/provenance.json

Usage:
  python3 tools/scrape_senado.py [--workers 12] [--years 2024-2026]
Standard library only. Caches raw HTML locally under cache_html/ (gitignored).
"""
import argparse
import concurrent.futures
import csv
import html as htmllib
import json
import re
import sys
import time
import unicodedata
import urllib.request
from datetime import datetime, timezone
from pathlib import Path

BASE_URL = "http://www.secretariasenado.gov.co/senado/basedoc/"
ARBOL_URL = BASE_URL + "arbol/"
ROOT = Path(__file__).resolve().parent.parent
CACHE_DIR = ROOT / "cache_html"
DATA_DIR = ROOT / "data"

# Canonical core corpus with clean human-readable law_ids.
# Crawled statutes whose stem is already here keep these canonical IDs & titles.
CORE_CATALOG = [
    # Constitutional & Organic
    ("constitucion-politica-1991", "constitucion_politica_1991", "Constitución Política de Colombia (1991)", "constitucion"),
    ("decreto-2591-1991", "decreto_2591_1991", "Decreto 2591 de 1991 (Acción de Tutela)", "constitucional"),
    ("ley-1755-2015", "ley_1755_2015", "Ley 1755 de 2015 (Derecho de Petición)", "estatutaria"),
    ("ley-1751-2015", "ley_1751_2015", "Ley 1751 de 2015 (Estatutaria de Salud)", "estatutaria"),
    ("ley-1581-2012", "ley_1581_2012", "Ley 1581 de 2012 (Protección de Datos Personales)", "estatutaria"),
    ("ley-0137-1994", "ley_0137_1994", "Ley 137 de 1994 (Estados de Excepción)", "estatutaria"),
    ("ley-0134-1994", "ley_0134_1994", "Ley 134 de 1994 (Mecanismos de Participación Ciudadana)", "estatutaria"),
    ("ley-1757-2015", "ley_1757_2015", "Ley 1757 de 2015 (Participación Democrática)", "estatutaria"),
    ("ley-0005-1992", "ley_0005_1992", "Ley 5 de 1992 (Reglamento del Congreso)", "organica"),
    ("ley-0270-1996", "ley_0270_1996", "Ley 270 de 1996 (Estatutaria de Administración de Justicia)", "estatutaria"),

    # Major Active Codes
    ("codigo-civil", "codigo_civil", "Código Civil", "codigo"),
    ("codigo-comercio", "codigo_comercio", "Código de Comercio (Decreto 410 de 1971)", "codigo"),
    ("codigo-sustantivo-trabajo", "codigo_sustantivo_trabajo", "Código Sustantivo del Trabajo", "codigo"),
    ("codigo-procesal-trabajo", "codigo_procedimental_laboral", "Código Procesal del Trabajo y de la Seguridad Social", "codigo"),
    ("ley-2452-2025", "ley_2452_2025", "Ley 2452 de 2025 (Nuevo Código Procesal del Trabajo)", "codigo"),
    ("codigo-penal", "ley_0599_2000", "Código Penal (Ley 599 de 2000)", "codigo"),
    ("codigo-procedimiento-penal", "ley_0906_2004", "Código de Procedimiento Penal (Ley 906 de 2004)", "codigo"),
    ("codigo-general-proceso", "ley_1564_2012", "Código General del Proceso (Ley 1564 de 2012)", "codigo"),
    ("cpaca", "ley_1437_2011", "CPACA — Código de Procedimiento Administrativo (Ley 1437 de 2011)", "codigo"),
    ("codigo-policia", "ley_1801_2016", "Código Nacional de Seguridad y Convivencia (Ley 1801 de 2016)", "codigo"),
    ("codigo-infancia-adolescencia", "ley_1098_2006", "Código de la Infancia y la Adolescencia (Ley 1098 de 2006)", "codigo"),
    ("codigo-general-disciplinario", "ley_1952_2019", "Código General Disciplinario (Ley 1952 de 2019)", "codigo"),
    ("codigo-transito", "ley_0769_2002", "Código Nacional de Tránsito Terrestre (Ley 769 de 2002)", "codigo"),
    ("codigo-extincion-dominio", "ley_1708_2014", "Código de Extinción de Dominio (Ley 1708 de 2014)", "codigo"),
    ("codigo-minas", "ley_0685_2001", "Código de Minas (Ley 685 de 2001)", "codigo"),
    ("codigo-penitenciario", "ley_0065_1993", "Código Penitenciario y Carcelario (Ley 65 de 1993)", "codigo"),
    ("codigo-penal-militar", "ley_1407_2010", "Código Penal Militar (Ley 1407 de 2010)", "codigo"),
    ("codigo-electoral", "decreto_2241_1986", "Código Electoral (Decreto 2241 de 1986)", "codigo"),
    ("codigo-recursos-naturales", "decreto_2811_1974", "Código de Recursos Naturales Renovables (Decreto 2811 de 1974)", "codigo"),
    ("codigo-sanitario", "ley_0009_1979", "Código Sanitario Nacional (Ley 9 de 1979)", "codigo"),
    ("codigo-regimen-municipal", "decreto_1333_1986", "Código de Régimen Municipal (Decreto 1333 de 1986)", "codigo"),
    ("codigo-regimen-departamental", "decreto_1222_1986", "Código de Régimen Departamental (Decreto 1222 de 1986)", "codigo"),

    # National Statutes (Estatutos)
    ("estatuto-tributario", "estatuto_tributario", "Estatuto Tributario (Decreto 624 de 1989)", "estatuto"),
    ("estatuto-organico-sistema-financiero", "estatuto_organico_sistema_financiero", "Estatuto Orgánico del Sistema Financiero (Decreto 663 de 1993)", "estatuto"),
    ("estatuto-organico-presupuesto", "decreto_0111_1996", "Estatuto Orgánico del Presupuesto (Decreto 111 de 1996)", "estatuto"),
    ("estatuto-contratacion-publica", "ley_0080_1993", "Estatuto General de Contratación Pública (Ley 80 de 1993)", "estatuto"),
    ("estatuto-consumidor", "ley_1480_2011", "Estatuto del Consumidor (Ley 1480 de 2011)", "estatuto"),
    ("estatuto-anticorrupcion", "ley_1474_2011", "Estatuto Anticorrupción (Ley 1474 de 2011)", "estatuto"),
    ("estatuto-arbitraje", "ley_1563_2012", "Estatuto de Arbitraje Nacional e Internacional (Ley 1563 de 2012)", "estatuto"),
    ("estatuto-conciliacion", "ley_2220_2022", "Estatuto de Conciliación (Ley 2220 de 2022)", "estatuto"),
    ("estatuto-notariado", "decreto_0960_1970", "Estatuto del Notariado (Decreto 960 de 1970)", "estatuto"),
    ("estatuto-registro-civil", "decreto_1260_1970", "Estatuto del Registro del Estado Civil (Decreto 1260 de 1970)", "estatuto"),
    ("estatuto-registro-inmobiliario", "ley_1579_2012", "Estatuto de Registro de Instrumentos Públicos (Ley 1579 de 2012)", "estatuto"),
    ("estatuto-transporte", "ley_0336_1996", "Estatuto Nacional de Transporte (Ley 336 de 1996)", "estatuto"),

    # Landmark Social Security, Labor, Tax, Corporate & Administrative Laws
    ("ley-0100-1993", "ley_0100_1993", "Ley 100 de 1993 (Sistema de Seguridad Social Integral)", "ley"),
    ("ley-0797-2003", "ley_0797_2003", "Ley 797 de 2003 (Reforma Pensional)", "ley"),
    ("ley-0789-2002", "ley_0789_2002", "Ley 789 de 2002 (Reforma Laboral y Protección Social)", "ley"),
    ("ley-2101-2021", "ley_2101_2021", "Ley 2101 de 2021 (Reducción de la Jornada Laboral)", "ley"),
    ("ley-2381-2024", "ley_2381_2024", "Ley 2381 de 2024 (Sistema de Protección Social Integral para la Vejez)", "ley"),
    ("ley-2466-2025", "ley_2466_2025", "Ley 2466 de 2025 (Reforma Laboral)", "ley"),
    ("ley-2277-2022", "ley_2277_2022", "Ley 2277 de 2022 (Reforma Tributaria)", "ley"),
    ("ley-2010-2019", "ley_2010_2019", "Ley 2010 de 2019 (Ley de Crecimiento Económico)", "ley"),
    ("ley-1819-2016", "ley_1819_2016", "Ley 1819 de 2016 (Reforma Tributaria Estructural)", "ley"),
    ("ley-1607-2012", "ley_1607_2012", "Ley 1607 de 2012 (Reforma Tributaria)", "ley"),
    ("ley-1258-2008", "ley_1258_2008", "Ley 1258 de 2008 (Sociedad por Acciones Simplificada - SAS)", "ley"),
    ("ley-1116-2006", "ley_1116_2006", "Ley 1116 de 2006 (Régimen de Insolvencia Empresarial)", "ley"),
    ("ley-0675-2001", "ley_0675_2001", "Ley 675 de 2001 (Régimen de Propiedad Horizontal)", "ley"),
    ("ley-0820-2003", "ley_0820_2003", "Ley 820 de 2003 (Régimen de Arrendamiento de Vivienda Urbana)", "ley"),
    ("ley-0142-1994", "ley_0142_1994", "Ley 142 de 1994 (Servicios Públicos Domiciliarios)", "ley"),
    ("ley-0115-1994", "ley_0115_1994", "Ley 115 de 1994 (Ley General de Educación)", "ley"),
    ("ley-0030-1992", "ley_0030_1992", "Ley 30 de 1992 (Educación Superior)", "ley"),
    ("ley-0099-1993", "ley_0099_1993", "Ley 99 de 1993 (Sistema Nacional Ambiental - SINA)", "ley"),
    ("ley-0388-1997", "ley_0388_1997", "Ley 388 de 1997 (Ordenamiento Territorial)", "ley"),
    ("ley-0489-1998", "ley_0489_1998", "Ley 489 de 1998 (Organización de la Administración Pública)", "ley"),
    ("ley-1150-2007", "ley_1150_2007", "Ley 1150 de 2007 (Eficiencia y Transparencia en Contratación Pública)", "ley"),
    ("ley-1314-2009", "ley_1314_2009", "Ley 1314 de 2009 (Normas de Contabilidad e Información Financiera)", "ley"),
    ("ley-1341-2009", "ley_1341_2009", "Ley 1341 de 2009 (Ley TIC)", "ley"),
]


def strip_accents(s: str) -> str:
    return "".join(c for c in unicodedata.normalize("NFD", s) if unicodedata.category(c) != "Mn")


def slug(s: str) -> str:
    s = strip_accents(s).lower().strip()
    s = re.sub(r"[^a-z0-9]+", "_", s).strip("_")
    return s[:48]


def fetch_url_cached(url: str, cache_name: str) -> str:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    p = CACHE_DIR / cache_name
    if p.exists():
        return p.read_text("utf-8", errors="replace")
    req = urllib.request.Request(url, headers={"User-Agent": "lean-colombian-law/0.2 (structural parser)"})
    for attempt in range(3):
        try:
            with urllib.request.urlopen(req, timeout=20) as r:
                raw = r.read().decode("latin-1", errors="replace")
            p.write_text(raw, encoding="utf-8")
            return raw
        except Exception as exc:
            if attempt == 2:
                raise RuntimeError(f"Failed fetching {url}: {exc}") from exc
            time.sleep(0.5 * (attempt + 1))
    raise RuntimeError(f"Unreachable: {url}")


def fetch_cached(filename: str) -> str:
    return fetch_url_cached(BASE_URL + filename, filename)


def fetch_arbol(page: str) -> str:
    return fetch_url_cached(ARBOL_URL + page, f"_arbol_{page}")


def extract_arbol_docs(page: str) -> list[tuple[str, str]]:
    """Return list of (stem, raw_title) linked from an arbol/ index page."""
    h = fetch_arbol(page)
    out = []
    for href, txt in re.findall(r'<a[^>]+href="([^"]+)"[^>]*>(.*?)</a>', h, re.S | re.I):
        if href.startswith("../") and href.endswith(".html"):
            stem = href[3:-5]
            if "_pr" in stem:
                continue
            title = re.sub(r"\s+", " ", htmllib.unescape(re.sub(r"<[^>]+>", " ", txt))).strip()
            out.append((stem, title))
    return out


def clean_title(stem: str, raw_title: str) -> str:
    t = re.sub(r"\s+", " ", raw_title).strip()
    if len(t) > 120:
        t = t[:117].rstrip() + "..."
    return t or stem.replace("_", " ").title()


def stem_to_law_id(stem: str) -> str:
    s = strip_accents(stem).lower().replace("_", "-")
    s = re.sub(r"[^a-z0-9\-]+", "-", s)
    s = re.sub(r"-+", "-", s).strip("-")
    return s


def discover_catalog(years_range: tuple[int, int] | None, include_extra: bool) -> list[tuple[str, str, str, str]]:
    """Build deduplicated catalog of (law_id, stem, short_title, category)."""
    by_stem: dict[str, tuple[str, str, str, str]] = {}
    used_ids: set[str] = set()

    def add(law_id: str, stem: str, title: str, category: str):
        if stem in by_stem:
            return
        if law_id in used_ids:
            law_id = stem_to_law_id(stem)
        if law_id in used_ids:
            return
        used_ids.add(law_id)
        by_stem[stem] = (law_id, stem, title, category)

    for entry in CORE_CATALOG:
        add(*entry)

    if not include_extra:
        return list(by_stem.values())

    print("Crawling Secretaría del Senado catalog trees...")

    # 1. All active Codes & Estatutos (arbol/7831.html)
    for stem, title in extract_arbol_docs("7831.html"):
        if " - D - " in title or " - I - " in title:
            continue
        cat = "estatuto" if "estatuto" in title.lower() else "codigo"
        add(stem_to_law_id(stem), stem, clean_title(stem, title), cat)

    # 2. All Leyes Estatutarias (arbol/7640.html)
    for stem, title in extract_arbol_docs("7640.html"):
        if " - D - " in title or " - I - " in title:
            continue
        add(stem_to_law_id(stem), stem, clean_title(stem, title), "estatutaria")

    # 3. All Leyes Orgánicas (arbol/7729.html)
    for stem, title in extract_arbol_docs("7729.html"):
        if " - D - " in title or " - I - " in title:
            continue
        add(stem_to_law_id(stem), stem, clean_title(stem, title), "organica")

    # 4. All Actos Legislativos (constitutional amendments under arbol/16380.html)
    h_al = fetch_arbol("16380.html")
    al_year_pages = re.findall(r'<a[^>]+href="(\d+\.html)"[^>]*>(\d{4})</a>', h_al, re.I)
    for yp, yr in al_year_pages:
        for stem, title in extract_arbol_docs(yp):
            if " - I - " in title or " - D - " in title:
                continue
            add(stem_to_law_id(stem), stem, clean_title(stem, title), "acto-legislativo")

    # 5. Chronological national laws for selected years (arbol/1183.html)
    if years_range is not None:
        y_lo, y_hi = years_range
        h_1183 = fetch_arbol("1183.html")
        yr_links = re.findall(r'<a[^>]+href="(\d+\.html)"[^>]*>LEYES\s+(\d{4})[^<]*</a>', h_1183, re.I)
        for yp, yr_str in yr_links:
            yr = int(yr_str)
            if y_lo <= yr <= y_hi:
                for stem, title in extract_arbol_docs(yp):
                    if " - D - " in title or " - I - " in title:
                        continue
                    add(stem_to_law_id(stem), stem, clean_title(stem, title), "ley")

    print(f"  Discovered {len(by_stem)} unique active statutes.")
    return list(by_stem.values())


def download_statute(stem: str) -> list[str]:
    first = fetch_cached(f"{stem}.html")
    # Discover _prNNN parts ONLY from the statute's own bookmark selector or own-stem links
    part_nums = set(re.findall(rf"{re.escape(stem)}_pr(\d{{3}})\.html", first))
    sel = re.search(r'<select[^>]*name="listabookmarks"[^>]*>(.*?)</select>', first, re.S | re.I)
    if sel:
        part_nums.update(re.findall(r'value="_pr(\d{3})', sel.group(1)))
    pages = [first]
    for pn in sorted(part_nums):
        pages.append(fetch_cached(f"{stem}_pr{pn}.html"))
    return pages


def _canonical_key(raw: str) -> str:
    # Preserve Spanish Ñ distinctly from N (e.g. Código Penal Art. 38-N vs Art. 38-Ñ)
    raw = raw.replace("Ñ", "NH").replace("ñ", "nh")
    s = strip_accents(raw).lower().strip()
    s = re.sub(r"^(art[ií]culo|art\.?)\s*", "", s)
    # Strip Spanish masculine ordinal suffix (1o., 2o, 1º, 1°) but NEVER strip letter suffixes like 55A/104B
    s = re.sub(r"(\d+)[oº°]\.?(?=$|[\s\-_])", r"\1", s)
    s = s.replace(" ", "-").replace("_", "-")
    s = re.sub(r"[^a-z0-9\-]+", "", s)
    s = re.sub(r"-+", "-", s).strip("-")
    # Normalize letter/latin suffixes consistently: 367b -> 367-b, 55a -> 55-a, 2bis -> 2-bis
    s = re.sub(r"^(\d+(?:-\d+)?)-?([a-z]+)$", r"\1-\2", s)
    return s


HEADING_NUM_RE = re.compile(
    r"^\s*ART[IÍ]CULO\s+(?:TRANSITORIO\s+)?(\d+[oº°]?(?:\s*-\s*\d+)?(?:\s*-?\s*(?:BIS|TER|QUATER|QUINQUIES|SEXIES|SEPTIES|OCTIES|NH|[A-Z])(?=\b|\.)(?:\s*\d+)?)?)",
    re.I,
)


def norm_article_key(raw_anchor: str, heading_text: str) -> tuple[str, str]:
    """Return (unit_kind, normalized_key). Prefer heading text over HTML anchor when unambiguous."""
    h_plain = strip_accents(heading_text.replace("Ñ", "NH").replace("ñ", "nh")).upper().strip()
    is_trans = "TRANSITORIO" in h_plain or raw_anchor.upper().startswith("TRANS")
    kind = "transitory" if is_trans else "article"

    src = ""
    hm = HEADING_NUM_RE.match(h_plain)
    if hm:
        src = _canonical_key(hm.group(1))
    if not src:
        a = re.sub(r"^transitorio[\s\-_]*", "", strip_accents(raw_anchor.replace("Ñ", "NH").replace("ñ", "nh")).lower().strip()) if is_trans else raw_anchor
        src = _canonical_key(a)
    if not src:
        src = slug(heading_text) or "sin-numero"
    if is_trans and not src.startswith("transitorio"):
        src = f"transitorio-{src}"
    return kind, src


def norm_target_key(raw_anchor: str) -> str:
    return _canonical_key(raw_anchor)


def clean_html_for_body(page_html: str) -> str:
    m_start = re.search(r"<!--\s*Inicio documento\s*-->", page_html, re.I)
    if m_start:
        page_html = page_html[m_start.end():]
    m_end = re.search(r"<!--\s*Fin documento\s*-->", page_html, re.I)
    if m_end:
        page_html = page_html[:m_end.start()]
    page_html = re.sub(r"<script[^>]*>.*?</script>", "", page_html, flags=re.S | re.I)
    page_html = re.sub(r"<style[^>]*>.*?</style>", "", page_html, flags=re.S | re.I)
    page_html = re.sub(r'<div[^>]*>\s*<a[^>]*class="caja_vja_encabezado[^"]*"[^>]*>.*?</a>\s*</div>', "", page_html, flags=re.S | re.I)
    page_html = re.sub(r'<table[^>]*class="caja_vja_[^"]*"[^>]*>.*?</table>', "", page_html, flags=re.S | re.I)
    page_html = re.sub(r'<p[^>]*>\s*<a[^>]*class="?antsig"?[^>]*>.*?</a>.*?</p>', "", page_html, flags=re.S | re.I)
    page_html = re.sub(r'<a[^>]*title="Ir al inicio"[^>]*>.*?</a>', "", page_html, flags=re.S | re.I)
    return page_html


def strip_editorial_brackets(text_or_html: str) -> str:
    return re.sub(r"&lt;[^&]*(?:&(?!(?:gt|lt);)[^&]*)*&gt;", " ", text_or_html)


def extract_edition(first_page: str) -> str:
    m = re.search(r"&Uacute;ltima actualizaci&oacute;n:\s*([^<\r\n]+)", first_page, re.I)
    if not m:
        m = re.search(r"ltima actualizaci[^:]*:\s*([^<\r\n]+)", first_page, re.I)
    if m:
        return htmllib.unescape(m.group(1)).strip()
    return ""


P_RE = re.compile(r"<p\b([^>]*)>(.*?)</p>", re.S | re.I)
ANCHOR_RE = re.compile(r'<a\b[^>]*\bname="([^"]+)"[^>]*>(.*?)</a>', re.S | re.I)
HREF_RE = re.compile(r'<a\b[^>]*\bhref="([^"]+)"[^>]*>(.*?)</a>', re.S | re.I)
HIER_RE = re.compile(
    r"^\s*(LIBRO|T[IÍ]TULO|CAP[IÍ]TULO|SECCI[OÓ]N)\s+([A-Z0-9IVXLCDMÁÉÍÓÚÑ\-]+(?:\s+(?:PRELIMINAR|[UÚ]NICO|PRIMERO|SEGUNDO|TERCERO|CUARTO|QUINTO|SEXTO|S[EÉ]PTIMO|OCTAVO|NOVENO|D[EÉ]CIMO|BIS))?)",
    re.I,
)
ART_HEAD_RE = re.compile(r"^\s*ART[IÍ]CULO\b", re.I)
REPEALED_NOTE_RE = re.compile(
    r"<\s*Art[ií]culo\s+(?:declarado\s+)?(?:derogado|inexequible|subrogado|sustituido|suprimido|retirado)",
    re.I,
)
NUMERAL_START_RE = re.compile(r"^\s*(\d+)[oº°]?[\.\)]\s+")
NUMERAL_REPEALED_RE = re.compile(
    r"^\s*(?:(\d+)[oº°]?[\.\)]\s*)?<\s*Numeral\s+(\d+)?[^>]*(?:derogado|inexequible|suprimido)",
    re.I,
)
LITERAL_START_RE = re.compile(r"^\s*([a-z])[\)\.]\s+")
PARAGRAFO_START_RE = re.compile(
    r"^\s*PAR[AÁ]GRAFO(?:\s+(TRANSITORIO(?:\s+\d+)?|\d+[oº°]?|[UÚ]NICO|PRIMERO|SEGUNDO|TERCERO|CUARTO|QUINTO))?\.?",
    re.I,
)
BEFORE_LINK_NUM_RE = re.compile(
    r"numeral(?:es)?\s+([\d,\syoº°]+?)\s+del\s+art[ií]culo\s*$",
    re.I,
)


def parse_statute(law_id: str, stem: str, short_title: str, category: str, pages: list[str], stem_to_law_id_map: dict[str, str]):
    edition = extract_edition(pages[0])
    combined_html = "\n".join(clean_html_for_body(p) for p in pages)

    hierarchy = {"book_id": "", "title_id": "", "chapter_id": "", "section_id": ""}
    units = []
    cur = None

    def flush_unit():
        nonlocal cur
        if cur is None:
            return
        units.append(cur)
        cur = None

    for pm in P_RE.finditer(combined_html):
        attrs, inner = pm.group(1), pm.group(2)
        plain_full = re.sub(r"\s+", " ", htmllib.unescape(re.sub(r"<[^>]+>", " ", inner))).strip()
        if not plain_full:
            continue

        am = ANCHOR_RE.search(inner)
        if am:
            anchor_name = htmllib.unescape(am.group(1)).strip()
            anchor_text = re.sub(r"\s+", " ", htmllib.unescape(re.sub(r"<[^>]+>", " ", am.group(2)))).strip()

            # Some headings open the anchor mid-word (<a name="868">A</a>RTICULO 868),
            # so also match the heading with its tags removed, not spaced out.
            unspaced = htmllib.unescape(re.sub(r"<[^>]+>", "", inner))
            if ART_HEAD_RE.match(anchor_text) or (
                re.match(r"^\d+(?:-\d+)?(?:[a-z])?$", anchor_name, re.I)
                and (ART_HEAD_RE.match(plain_full) or ART_HEAD_RE.match(unspaced))
            ):
                flush_unit()
                kind, key = norm_article_key(anchor_name, anchor_text)
                after_anchor = inner[am.end():]
                cur = {
                    "law_id": law_id,
                    "unit_kind": kind,
                    "article_key": key,
                    "raw_anchor": anchor_name,
                    "heading": anchor_text[:160],
                    "book_id": hierarchy["book_id"],
                    "title_id": hierarchy["title_id"],
                    "chapter_id": hierarchy["chapter_id"],
                    "section_id": hierarchy["section_id"],
                    "paragraphs_html": [after_anchor],
                    "paragraphs_centered": [False],
                }
                continue

            hm = HIER_RE.match(anchor_text) or HIER_RE.match(plain_full)
            if hm and ("centrado" in attrs.lower() or anchor_name.lower().startswith("nivel")):
                lvl = strip_accents(hm.group(1)).lower()
                val = slug(hm.group(2))
                if lvl == "libro":
                    hierarchy["book_id"] = f"libro:{val}"
                    hierarchy["title_id"] = ""
                    hierarchy["chapter_id"] = ""
                    hierarchy["section_id"] = ""
                elif lvl == "titulo":
                    hierarchy["title_id"] = f"titulo:{val}"
                    hierarchy["chapter_id"] = ""
                    hierarchy["section_id"] = ""
                elif lvl == "capitulo":
                    hierarchy["chapter_id"] = f"capitulo:{val}"
                    hierarchy["section_id"] = ""
                elif lvl == "seccion":
                    hierarchy["section_id"] = f"seccion:{val}"
                continue

        if "centrado" in attrs.lower():
            hm = HIER_RE.match(plain_full)
            if hm:
                lvl = strip_accents(hm.group(1)).lower()
                val = slug(hm.group(2))
                if lvl == "libro":
                    hierarchy["book_id"] = f"libro:{val}"
                    hierarchy["title_id"] = ""
                    hierarchy["chapter_id"] = ""
                    hierarchy["section_id"] = ""
                elif lvl == "titulo":
                    hierarchy["title_id"] = f"titulo:{val}"
                    hierarchy["chapter_id"] = ""
                    hierarchy["section_id"] = ""
                elif lvl == "capitulo":
                    hierarchy["chapter_id"] = f"capitulo:{val}"
                    hierarchy["section_id"] = ""
                elif lvl == "seccion":
                    hierarchy["section_id"] = f"seccion:{val}"
                continue

        if cur is not None:
            cur["paragraphs_html"].append(inner)
            cur["paragraphs_centered"].append("centrado" in attrs.lower())

    flush_unit()

    unit_rows = []
    ref_rows = []
    ordinals = {"article": 0, "transitory": 0}

    for u in units:
        kind = u["unit_kind"]
        ordinal = ordinals[kind]
        ordinals[kind] += 1
        unit_id = f"{'art' if kind == 'article' else 'tr'}_{ordinal}_{u['article_key']}"

        raw_pars = u["paragraphs_html"]
        full_pars = []
        subst_pars_html = []
        subst_pars_plain = []
        for ph in raw_pars:
            fp = re.sub(r"\s+", " ", htmllib.unescape(re.sub(r"<[^>]+>", " ", ph))).strip()
            full_pars.append(fp)
            sh = strip_editorial_brackets(ph)
            sp = re.sub(r"\s+", " ", htmllib.unescape(re.sub(r"<[^>]+>", " ", sh))).strip()
            sp_clean = re.sub(r"<[^>]{5,}>", " ", sp)
            sp_clean = re.sub(r"\s+", " ", sp_clean).strip()
            subst_pars_html.append(sh)
            subst_pars_plain.append(sp_clean)

        combined_full = " ".join(full_pars).strip()
        # Centered paragraphs after a repealed article are the headings of the next
        # section, not text left in force, so they can't count against the repeal.
        own_text = [sp for sp, centered in zip(subst_pars_plain, u["paragraphs_centered"]) if not centered]
        # A title can run past its anchor (ET art. 126). What precedes the repeal
        # note in the heading paragraph is that title.
        note = REPEALED_NOTE_RE.search(full_pars[0])
        if note:
            own_text[0] = re.sub(r"<[^>]{5,}>", " ", full_pars[0][note.start():])
        combined_subst = re.sub(r"\s+", " ", " ".join(own_text)).strip()

        has_rep_marker = bool(REPEALED_NOTE_RE.search(combined_full))
        if not has_rep_marker and re.match(r"^(?:DEROGADO|INEXEQUIBLE|SUBROGADO)\b\.?$", combined_subst, re.I):
            has_rep_marker = True
        is_repealed = has_rep_marker and (
            len(combined_subst) <= 20
            or re.match(r"^(?:DEROGADO|INEXEQUIBLE|SUBROGADO)\b\.?$", combined_subst, re.I) is not None
        )

        numerales = []
        repealed_numerales = []
        literales = []
        paragrafos = []
        active_incisos = 0

        for fp, sp in zip(full_pars, subst_pars_plain):
            if sp:
                active_incisos += 1
            m_rnum = NUMERAL_REPEALED_RE.match(fp)
            if m_rnum and len(sp) <= 15:
                num = m_rnum.group(1) or m_rnum.group(2)
                if num and num not in repealed_numerales:
                    repealed_numerales.append(num)
                continue
            m_num = NUMERAL_START_RE.match(sp)
            if m_num:
                num = m_num.group(1)
                if int(num) <= 150 and num not in numerales:
                    numerales.append(num)
            m_lit = LITERAL_START_RE.match(sp)
            if m_lit:
                lit = m_lit.group(1).lower()
                if lit not in literales:
                    literales.append(lit)
            m_par = PARAGRAFO_START_RE.match(sp)
            if m_par:
                ptag = m_par.group(1)
                ptag = slug(ptag) if ptag else "unico"
                if ptag not in paragrafos:
                    paragrafos.append(ptag)

        unit_rows.append({
            "law_id": law_id,
            "unit_id": unit_id,
            "unit_kind": kind,
            "ordinal": ordinal,
            "article_key": u["article_key"],
            "is_repealed": "true" if is_repealed else "false",
            "numerales": "|".join(numerales),
            "repealed_numerales": "|".join(repealed_numerales),
            "literales": "|".join(literales),
            "paragrafos": "|".join(paragrafos),
            "incisos": max(active_incisos, 0),
            "book_id": u["book_id"],
            "title_id": u["title_id"],
            "chapter_id": u["chapter_id"],
            "section_id": u["section_id"],
        })

        if not is_repealed:
            seen_in_unit = set()
            pos_in_unit = 0
            for sh in subst_pars_html:
                for hm in HREF_RE.finditer(sh):
                    href = hm.group(1).strip()
                    if not href or href.startswith("javascript:") or "#" not in href:
                        continue
                    file_part, frag = href.split("#", 1)
                    if not frag or frag.lower() in ("top", "inicio") or frag.lower().startswith("nivel"):
                        continue
                    if file_part == "":
                        target_stem = stem
                    else:
                        fname = file_part.rsplit("/", 1)[-1]
                        if not fname.endswith(".html"):
                            continue
                        target_stem = re.sub(r"_pr\d{3}$", "", fname[:-5])
                    if target_stem not in stem_to_law_id_map:
                        continue
                    target_law_id = stem_to_law_id_map[target_stem]
                    cited_key = norm_target_key(frag)
                    if not cited_key or cited_key == "0" or not re.match(r"^[1-9]", cited_key):
                        continue
                    if target_law_id == law_id and cited_key == u["article_key"]:
                        continue

                    before_plain = re.sub(r"\s+", " ", htmllib.unescape(re.sub(r"<[^>]+>", " ", sh[:hm.start()])))
                    cited_nums = []
                    m_bn = BEFORE_LINK_NUM_RE.search(before_plain[-80:])
                    if m_bn:
                        cited_nums = re.findall(r"\d+", m_bn.group(1))
                        cited_nums = [n for n in dict.fromkeys(cited_nums) if int(n) <= 150]

                    dedup_key = (target_law_id, cited_key, "|".join(cited_nums))
                    if dedup_key in seen_in_unit:
                        continue
                    seen_in_unit.add(dedup_key)
                    pos_in_unit += 1
                    ref_rows.append({
                        "law_id": law_id,
                        "unit_id": unit_id,
                        "source_article_key": u["article_key"],
                        "position_in_unit": pos_in_unit,
                        "target_law_id": target_law_id,
                        "cited_key": cited_key,
                        "cited_numerales": "|".join(cited_nums),
                        "extraction_kind": "senado_href",
                    })

    law_row = {
        "law_id": law_id,
        "stem": stem,
        "short_title": short_title,
        "category": category,
        "source_url": f"{BASE_URL}{stem}.html",
        "edition_published_at": edition,
        "pages_count": len(pages),
        "articles_count": ordinals["article"],
        "transitorios_count": ordinals["transitory"],
    }
    return law_row, unit_rows, ref_rows


def parse_years(raw: str) -> tuple[int, int] | None:
    if not raw or raw.lower() == "none":
        return None
    if "-" in raw:
        a, b = raw.split("-", 1)
        return int(a), int(b)
    y = int(raw)
    return y, y


def main():
    parser = argparse.ArgumentParser(description="Scrape Colombian statutes from Secretaría del Senado")
    parser.add_argument("--workers", type=int, default=12, help="Concurrent HTTP fetch workers")
    parser.add_argument("--years", type=str, default="2024-2026", help="Chronological years to crawl (e.g. 2024-2026, 1992-2026, or none)")
    parser.add_argument("--core-only", action="store_true", help="Only scrape the curated 67-statute core catalog")
    args = parser.parse_args()

    t0 = time.time()
    years_range = parse_years(args.years)
    catalog = discover_catalog(years_range, include_extra=not args.core_only)
    stem_to_law_id_map = {stem: law_id for law_id, stem, _, _ in catalog}

    print(f"Downloading {len(catalog)} Colombian national statutes from Secretaría del Senado...")
    pages_by_law = {}
    errors = []

    def worker(entry):
        law_id, stem, short_title, category = entry
        pages = download_statute(stem)
        return law_id, pages

    with concurrent.futures.ThreadPoolExecutor(max_workers=args.workers) as ex:
        futs = {ex.submit(worker, entry): entry for entry in catalog}
        done = 0
        for fut in concurrent.futures.as_completed(futs):
            entry = futs[fut]
            done += 1
            try:
                law_id, pages = fut.result()
                pages_by_law[law_id] = pages
                if done % 50 == 0 or done == len(catalog):
                    print(f"  [{done}/{len(catalog)}] fetched {law_id} ({len(pages)} pages)")
            except Exception as exc:
                errors.append((entry[0], str(exc)))

    if errors:
        print(f"Note: {len(errors)} statutes skipped due to HTTP errors (first 5: {errors[:5]})", file=sys.stderr)

    # Filter stem map to only successfully downloaded statutes with >= 1 article
    print("Parsing structural AST and citations...")
    law_rows = []
    all_units = []
    all_refs = []

    # First pass: parse units to identify statutes with at least 1 article
    parsed_cache = []
    for entry in catalog:
        law_id, stem, short_title, category = entry
        if law_id not in pages_by_law:
            continue
        lrow, urows, rrows = parse_statute(law_id, stem, short_title, category, pages_by_law[law_id], stem_to_law_id_map)
        if lrow["articles_count"] == 0 and lrow["transitorios_count"] == 0:
            continue
        parsed_cache.append((lrow, urows, rrows))

    valid_law_ids = {lrow["law_id"] for lrow, _, _ in parsed_cache}
    for lrow, urows, rrows in parsed_cache:
        law_rows.append(lrow)
        all_units.extend(urows)
        all_refs.extend(r for r in rrows if r["target_law_id"] in valid_law_ids)

    DATA_DIR.mkdir(parents=True, exist_ok=True)

    def write_csv(path: Path, fieldnames: list[str], rows: list[dict]):
        with path.open("w", encoding="utf-8", newline="") as f:
            w = csv.DictWriter(f, fieldnames=fieldnames)
            w.writeheader()
            w.writerows(rows)

    write_csv(
        DATA_DIR / "laws.csv",
        ["law_id", "stem", "short_title", "category", "source_url", "edition_published_at", "pages_count", "articles_count", "transitorios_count"],
        sorted(law_rows, key=lambda r: r["law_id"]),
    )
    write_csv(
        DATA_DIR / "units.csv",
        ["law_id", "unit_id", "unit_kind", "ordinal", "article_key", "is_repealed", "numerales", "repealed_numerales", "literales", "paragrafos", "incisos", "book_id", "title_id", "chapter_id", "section_id"],
        all_units,
    )
    write_csv(
        DATA_DIR / "references.csv",
        ["law_id", "unit_id", "source_article_key", "position_in_unit", "target_law_id", "cited_key", "cited_numerales", "extraction_kind"],
        all_refs,
    )

    provenance = {
        "source": "Secretaría del Senado de la República de Colombia (Avance Jurídico basedoc)",
        "base_url": BASE_URL,
        "scraped_at_utc": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        "years_crawled": args.years,
        "statutes_scraped": len(law_rows),
        "total_pages": sum(r["pages_count"] for r in law_rows),
        "total_articles": sum(r["articles_count"] for r in law_rows),
        "total_transitorios": sum(r["transitorios_count"] for r in law_rows),
        "total_references": len(all_refs),
        "intra_law_references": sum(1 for r in all_refs if r["law_id"] == r["target_law_id"]),
        "cross_law_references": sum(1 for r in all_refs if r["law_id"] != r["target_law_id"]),
    }
    (DATA_DIR / "provenance.json").write_text(json.dumps(provenance, indent=2, ensure_ascii=False) + "\n", encoding="utf-8")

    dt = time.time() - t0
    print(f"\nDone in {dt:.1f}s:")
    print(json.dumps(provenance, indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
