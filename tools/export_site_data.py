#!/usr/bin/env python3
"""
Exports site/site-data.json from data/*.csv, faults/*.csv, and summary.json
for the static interactive explorer in site/index.html.

Usage:
  python3 tools/export_site_data.py
Standard library only; deterministic output.
"""
import csv
import json
import re
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
FAULTS = ROOT / "faults"
SITE = ROOT / "site"


def read_csv(path: Path) -> list[dict]:
    if not path.exists():
        return []
    with path.open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def module_name(law_id: str) -> str:
    return "L_" + re.sub(r"[^A-Za-z0-9]", "_", law_id)


FORMAL_MODULES = [
    {
        "file": "CoLaw/Basic.lean",
        "name": "CoLaw.Basic",
        "scope": "Core Structural Engine & Meta-Theory",
        "theorems": 6,
        "summary": "Single-pass O(N+M) scanRefs, UTF-8 ByteTrie + scanDups, and 6 induction proofs of resolution soundness, duplicate completeness, key uniqueness, and absence soundness.",
    },
    {
        "file": "CoLaw/Mutation.lean",
        "name": "CoLaw.Mutation",
        "scope": "Negative & Mutation Test Suite",
        "theorems": 7,
        "summary": "Proves deleted articles, repealed articles, repealed numerales, missing numerales, duplicate keys, and corrupted tries are always caught by the kernel verifier.",
    },
    {
        "file": "CoLaw/EstatutoTributario.lean",
        "name": "CoLaw.EstatutoTributario",
        "scope": "ET Art. 241 (Ley 2010/2019) & Art. 336 (Ley 2277/2022)",
        "theorems": 6,
        "summary": "Discovers and proves the 1,700 UVT rounding micro-cliff (1,028% marginal rate, -0.0928 UVT net drop), taxpayer-favorable dips at 8,670 & 31,000 UVT, and exact Art. 336 cap crossover at 3,350 UVT.",
    },
    {
        "file": "CoLaw/PrestacionesCst.lean",
        "name": "CoLaw.PrestacionesCst",
        "scope": "CST Art. 64 Severance & Auxilio de Transporte",
        "theorems": 7,
        "summary": "Universal 2 SMMLV Auxilio de Transporte cliff & dead zone; universal 10 SMMLV CST Art. 64 severance cliff across all tenures and its 50% year-1 dead zone ([10, 15) SMMLV).",
    },
    {
        "file": "CoLaw/SeguridadSocial.lean",
        "name": "CoLaw.SeguridadSocial",
        "scope": "Ley 100 Art. 27 / Ley 797 FSP & Salario Integral",
        "theorems": 3,
        "summary": "Universal 6-cliff theorem for Fondo de Solidaridad Pensional (4, 16, 17, 18, 19, 20 SMMLV whole-base jumps), 4 SMMLV dead zone, and Salario Integral 25 SMMLV IBC cap threshold.",
    },
    {
        "file": "CoLaw/ReformaPensional2381.lean",
        "name": "CoLaw.ReformaPensional2381",
        "scope": "Ley 2381 de 2024 (Reforma Pensional)",
        "theorems": 8,
        "summary": "Exact 2.3 SMMLV Pillar conservation (Colpensiones + ACCAI), 75%/25% contribution split, 5 amplified whole-base FSP cliffs in Art. 20 (up to -7.7% of 1 SMMLV at 11 SMMLV, plus <= 20 boundary nuance), and Art. 32 women's weeks schedule (1300 -> 1000).",
    },
    {
        "file": "CoLaw/JornadaLey2101.lean",
        "name": "CoLaw.JornadaLey2101",
        "scope": "Ley 2101 de 2021 & CST Art. 161",
        "theorems": 8,
        "summary": "Monotone 48h -> 42h reduction, exact 8/7 (+14.29%) hourly wage appreciation, Art. 6 large-employer zero-reduction plateau (44-2 = 42 in 2025 vs 42-0 = 42 in 2026), and 5-day vs 6-day flexible schedule feasibility.",
    },
    {
        "file": "CoLaw/ReformaLaboral2466.lean",
        "name": "CoLaw.ReformaLaboral2466",
        "scope": "Ley 2466 de 2025 (CST Arts. 160 & 179)",
        "theorems": 7,
        "summary": "Night shift expansion (21:00 -> 19:00, tripling evening shift night hours), Sunday surcharge transition (75% -> 80% -> 90% -> 100%), and exact 64/49 (+30.61%) compounded Ley 2101 + Ley 2466 Sunday hourly cost ratio.",
    },
    {
        "file": "CoLaw/ConstitucionAuditoria.lean",
        "name": "CoLaw.ConstitucionAuditoria",
        "scope": "Constitución Política de Colombia (1991)",
        "theorems": 8,
        "summary": "Linked to compiled L_constitucion_politica_1991 (zero duplicate keys, 380+ permanent & 60+ transitory articles), Arts. 145/146/151/153/375 quorum hierarchy, Senate 108-seat Acto Legislativo 28 -> 55 escalation gap, and Art. 86 Tutela 10-day deadline.",
    },
    {
        "file": "CoLaw/ProcesalCpacaCgp.lean",
        "name": "CoLaw.ProcesalCpacaCgp",
        "scope": "CGP (Ley 1564/2012), CPACA & Ley 1755/2015",
        "theorems": 6,
        "summary": "CGP Art. 25 exact cuantía partition, Art. 321 40 SMMLV appealability cliff (única vs doble instancia), Ley 1755 petition deadlines (10 < 15 < 30 days, 2x cap), and CPACA Art. 83/164 caducidad ordering.",
    },
    {
        "file": "CoLaw/JurisprudenciaConstitucional.lean",
        "name": "CoLaw.JurisprudenciaConstitucional",
        "scope": "Corte Constitucional Divergences (Level 3.5)",
        "theorems": 5,
        "summary": "Sentencia C-197/2023 300-week divergence vs literal Ley 100 Art. 33, Ley 2381 Art. 36 child credit 850-week floor (450-week max reduction), and Art. 75 transition 150-week gender band (750 vs 900 weeks).",
    },
    {
        "file": "CoLaw/ParchesVerificados.lean",
        "name": "CoLaw.ParchesVerificados",
        "scope": "Verified Before/After Legislative Patches",
        "theorems": 7,
        "summary": "Universal monotonicity proofs eliminating the Auxilio de Transporte cliff, all 6 Ley 797 FSP cliffs, all 5 Ley 2381 Art. 20 FSP cliffs, the ET Art. 241 1,700 UVT micro-cliff, and the CST Art. 64 severance cliff.",
    },
    {
        "file": "CoLaw/BillLinter.lean",
        "name": "CoLaw.BillLinter",
        "scope": "Pre-Publication Legislative Bill Linter",
        "theorems": 3,
        "summary": "Formal lintBill simulator in Lean 4 + replays of real Colombian statutory breakages (ET Art. 191 -> Art. 207-2 and Ley 142 Art. 19 -> C.Co. Art. 457).",
    },
]


def main():
    summary = json.loads((ROOT / "summary.json").read_text("utf-8"))
    provenance = json.loads((DATA / "provenance.json").read_text("utf-8"))
    laws_raw = read_csv(DATA / "laws.csv")
    units_raw = read_csv(DATA / "units.csv")
    refs_raw = read_csv(DATA / "references.csv")

    repealed_by_law = defaultdict(int)
    active_unit_keys = set()
    for u in units_raw:
        if u["unit_kind"] == "article":
            if u["is_repealed"] == "true":
                repealed_by_law[u["law_id"]] += 1
            else:
                active_unit_keys.add((u["law_id"], u["article_key"]))

    incoming_counts = defaultdict(int)
    outgoing_counts = defaultdict(int)
    # Build live citation index for in-browser bill linter (active targets only)
    citation_index = defaultdict(lambda: defaultdict(list))
    for r in refs_raw:
        tlaw = r["target_law_id"]
        slaw = r["law_id"]
        ckey = r["cited_key"]
        incoming_counts[tlaw] += 1
        outgoing_counts[slaw] += 1
        if (tlaw, ckey) in active_unit_keys:
            citation_index[tlaw][ckey].append([slaw, r["source_article_key"]])

    fault_kinds = ["repealed_targets", "repealed_numerales", "missing_numerales", "duplicate_keys", "unresolved"]
    faults_data = {}
    fault_counts_by_law = defaultdict(int)
    for fk in fault_kinds:
        rows = read_csv(FAULTS / f"{fk}.csv")
        faults_data[fk] = rows
        for r in rows:
            target = r.get("target_law_id") or r.get("law_id")
            if target:
                fault_counts_by_law[target] += 1

    laws_out = []
    for l in laws_raw:
        lid = l["law_id"]
        laws_out.append({
            "id": lid,
            "title": l["short_title"],
            "cat": l["category"],
            "url": l["source_url"],
            "edition": l["edition_published_at"],
            "arts": int(l["articles_count"]),
            "trans": int(l["transitorios_count"]),
            "rep": repealed_by_law[lid],
            "in_refs": incoming_counts[lid],
            "out_refs": outgoing_counts[lid],
            "faults": fault_counts_by_law[lid],
            "mod": f"CoLaw/Gen/{module_name(lid)}.lean",
        })

    # Convert citation_index to compact plain dict sorted deterministically
    cit_out = {
        tlaw: {ckey: sorted(sites) for ckey, sites in sorted(arts.items())}
        for tlaw, arts in sorted(citation_index.items())
    }

    payload = {
        "summary": summary,
        "provenance": provenance,
        "modules": FORMAL_MODULES,
        "laws": laws_out,
        "faults": faults_data,
        "citation_index": cit_out,
    }

    SITE.mkdir(parents=True, exist_ok=True)
    out_path = SITE / "site-data.json"
    out_path.write_text(json.dumps(payload, ensure_ascii=False, separators=(",", ":")), encoding="utf-8")
    size_kb = out_path.stat().st_size / 1024
    print(f"Exported {out_path} ({size_kb:.1f} KB): {len(laws_out)} statutes, {len(FORMAL_MODULES)} formal modules, {sum(len(v) for v in faults_data.values())} fault rows.")


if __name__ == "__main__":
    main()
