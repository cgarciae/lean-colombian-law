#!/usr/bin/env python3
"""
Generates CoLaw/Gen/*.lean (one module per Colombian statute), CoLaw.lean,
faults/*.csv, and summary.json from data/*.csv.

Expected fault lists are computed deterministically here and written into each
module as Lean 4 theorem statements; `lake build` fails unless the Lean 4 kernel
computes the exact same results and verifies duplicate completeness, key absence,
per-numeral repeal status, and numeral-level existence.

Usage:
  python3 tools/generate.py
Standard library only; deterministic output.
"""
import csv
import json
import re
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"
GEN = ROOT / "CoLaw" / "Gen"
FAULTS = ROOT / "faults"
CHUNK = 400


def read_csv(name: str) -> list[dict]:
    with (DATA / f"{name}.csv").open(encoding="utf-8", newline="") as f:
        return list(csv.DictReader(f))


def lean_str(text: str) -> str:
    return (
        '"'
        + text.replace("\\", "\\\\")
        .replace('"', '\\"')
        .replace("\n", "\\n")
        .replace("\t", "\\t")
        + '"'
    )


def lean_list(items, render, type_name: str) -> str:
    if not items:
        return f"([] : List {type_name})"
    return "[" + ", ".join(render(i) for i in items) + "]"


def module_name(law_id: str) -> str:
    return "L_" + re.sub(r"[^A-Za-z0-9]", "_", law_id)


def parse_pipe_list(raw: str) -> list[str]:
    if not raw:
        return []
    return list(dict.fromkeys(x.strip() for x in raw.split("|") if x.strip()))


def build_byte_trie_defs(first_map: dict[str, int]) -> list[str]:
    trie = {"val": None, "ch": {}}
    for key, pos in first_map.items():
        cur = trie
        for byte in key.encode("utf-8"):
            cur = cur["ch"].setdefault(byte, {"val": None, "ch": {}})
        cur["val"] = pos

    def render(node) -> str:
        v = f"(some {node['val']})" if node["val"] is not None else "none"
        if not node["ch"]:
            return f"(ByteTrie.node {v} [])"
        children = ", ".join(f"({b}, {render(sub)})" for b, sub in sorted(node["ch"].items()))
        return f"(ByteTrie.node {v} [{children}])"

    lines = []
    top_items = []
    for idx, (b, sub) in enumerate(sorted(trie["ch"].items())):
        dname = f"trie_{idx}"
        lines.append(f"def {dname} : ByteTrie := {render(sub)}")
        top_items.append(f"({b}, {dname})")
    root_v = f"(some {trie['val']})" if trie["val"] is not None else "none"
    lines.append(f"def keyTrie : ByteTrie := ByteTrie.node {root_v} [{', '.join(top_items)}]")
    return lines


def section_path(row: dict) -> str:
    parts = [row.get(c, "") for c in ("book_id", "title_id", "chapter_id", "section_id")]
    return "/".join(p for p in parts if p)


def unit_lean(row: dict, key: str, sec_ref: str | None = None) -> str:
    nums = parse_pipe_list(row.get("numerales", ""))
    rnums = parse_pipe_list(row.get("repealed_numerales", ""))
    lits = parse_pipe_list(row.get("literales", ""))
    pars = parse_pipe_list(row.get("paragrafos", ""))
    rnum_part = (", repealedNumerales := " + lean_list(rnums, lean_str, "String")) if rnums else ""
    par_part = (", paragrafos := " + lean_list(pars, lean_str, "String")) if pars else ""
    sec_part = f", sectionPath := {sec_ref}" if sec_ref else ""
    return (
        "{ key := " + lean_str(key)
        + ", repealed := " + row["is_repealed"]
        + ", numerales := " + lean_list(nums, lean_str, "String")
        + rnum_part
        + ", literales := " + lean_list(lits, lean_str, "String")
        + par_part
        + ", incisos := " + row["incisos"]
        + sec_part
        + " }"
    )


def ref_lean(r) -> str:
    pos, site, ckey, cnums = r
    num_part = (", citedNumerales := " + lean_list(cnums, lean_str, "String")) if cnums else ""
    return f"{{ pos := {pos}, site := {lean_str(site)}, citedKey := {lean_str(ckey)}{num_part} }}"


def chunked_defs(prefix: str, items: list, render, type_name: str) -> list[str]:
    lines, parts = [], []
    for start in range(0, len(items), CHUNK):
        part = f"{prefix}_{start // CHUNK}"
        lines.append(
            f"def {part} : List {type_name} := "
            + lean_list(items[start : start + CHUNK], render, type_name)
        )
        parts.append(part)
    body = " ++ ".join(parts) if parts else f"([] : List {type_name})"
    lines.append(f"def {prefix} : List {type_name} := {body}")
    return lines


def main():
    laws = sorted(read_csv("laws"), key=lambda r: r["law_id"])
    units_by_law = defaultdict(lambda: {"article": [], "transitory": []})
    for row in read_csv("units"):
        units_by_law[row["law_id"]][row["unit_kind"]].append(row)
    for group in units_by_law.values():
        for kind in group:
            group[kind].sort(key=lambda r: int(r["ordinal"]))

    refs_by_target = defaultdict(list)
    for row in read_csv("references"):
        refs_by_target[row["target_law_id"]].append(row)

    names = [module_name(law["law_id"]) for law in laws]
    assert len(set(names)) == len(names), "Duplicate generated module name"

    GEN.mkdir(parents=True, exist_ok=True)
    expected_gen = {f"{n}.lean" for n in names}
    for old in GEN.glob("*.lean"):
        if old.name not in expected_gen:
            old.unlink()

    fault_rows = {
        "unresolved": [],
        "repealed_targets": [],
        "repealed_numerales": [],
        "missing_numerales": [],
        "duplicate_keys": [],
    }
    totals = defaultdict(int)

    for law, name in zip(laws, names):
        law_id = law["law_id"]
        articles = units_by_law[law_id]["article"]
        transitorios = units_by_law[law_id]["transitory"]
        keys = [a["article_key"] for a in articles]
        art_num_sets = [set(parse_pipe_list(a.get("numerales", ""))) for a in articles]
        art_rnum_sets = [set(parse_pipe_list(a.get("repealed_numerales", ""))) for a in articles]

        first: dict[str, int] = {}
        duplicates: list[tuple[int, int]] = []
        for idx, k in enumerate(keys):
            if k in first:
                duplicates.append((idx, first[k]))
            else:
                first[k] = idx

        incoming = refs_by_target.get(law_id, [])
        # Assign claimed position (or len(articles) if unresolved) and sort by pos for O(N+M) scan
        enriched = []
        for r in incoming:
            ckey = r["cited_key"]
            pos = first.get(ckey, len(articles))
            cnums = parse_pipe_list(r.get("cited_numerales", ""))
            site = f"{r['law_id']}/{r['unit_id']}"
            enriched.append((pos, site, ckey, cnums, r))
        enriched.sort(key=lambda t: (t[0], t[1], t[2]))

        refs = [(pos, site, ckey, cnums) for pos, site, ckey, cnums, _ in enriched]
        unresolved = []
        repealed = []
        repealed_nums = []
        missing_nums = []

        for pos, site, ckey, cnums, r in enriched:
            if pos >= len(articles) or keys[pos] != ckey:
                unresolved.append((site, ckey))
                fault_rows["unresolved"].append(r)
            else:
                target_art = articles[pos]
                if target_art["is_repealed"] == "true":
                    repealed.append((site, ckey))
                    fault_rows["repealed_targets"].append(r)
                elif art_num_sets[pos] and cnums:
                    for cn in cnums:
                        if cn in art_rnum_sets[pos]:
                            repealed_nums.append((site, ckey, cn))
                            fault_rows["repealed_numerales"].append(
                                {**r, "cited_numeral": cn, "repealed_numerales": "|".join(sorted(art_rnum_sets[pos]))}
                            )
                        elif cn not in art_num_sets[pos]:
                            missing_nums.append((site, ckey, cn))
                            fault_rows["missing_numerales"].append(
                                {**r, "cited_numeral": cn, "available_numerales": "|".join(sorted(art_num_sets[pos]))}
                            )

        for later, earlier in duplicates:
            fault_rows["duplicate_keys"].append(
                {
                    "law_id": law_id,
                    "article_key": keys[later],
                    "unit_id": articles[later]["unit_id"],
                    "first_unit_id": articles[earlier]["unit_id"],
                    "position": later,
                    "first_position": earlier,
                }
            )

        pair = lambda p: f"({lean_str(p[0])}, {lean_str(p[1])})"
        triple = lambda p: f"({lean_str(p[0])}, {lean_str(p[1])}, {lean_str(p[2])})"
        unres_keys = sorted(set(k for _, k in unresolved))

        sec_paths = []
        sec_index = {}
        for u in articles + transitorios:
            sp = section_path(u)
            if sp and sp not in sec_index:
                sec_index[sp] = f"h_{len(sec_paths)}"
                sec_paths.append(sp)
        sec_defs = [f"def h_{i} : String := {lean_str(sp)}" for i, sp in enumerate(sec_paths)]
        sec_list_expr = "[" + ", ".join(f"h_{i}" for i in range(len(sec_paths))) + "]" if sec_paths else "([] : List String)"
        art_items = [(a, k, sec_index.get(section_path(a))) for a, k in zip(articles, keys)]
        tr_items = [(t, t["article_key"], sec_index.get(section_path(t))) for t in transitorios]
        edition = law.get("edition_published_at", "") or ""

        lines = [
            "-- Generated by tools/generate.py from data/*.csv. Do not edit by hand.",
            f"-- {law['short_title']} ({law_id})",
            "import CoLaw.Basic",
            "",
            "set_option maxRecDepth 100000",
            "",
            f"namespace CoLaw.Gen.{name}",
            "open CoLaw",
            "",
            *sec_defs,
            *chunked_defs("articles", art_items, lambda p: unit_lean(*p), "CoLaw.Unit"),
            *chunked_defs("transitorios", tr_items, lambda p: unit_lean(*p), "CoLaw.Unit"),
            f"def law : Law := {{ id := {lean_str(law_id)}, edition := {lean_str(edition)}, sections := {sec_list_expr}, articles := articles, transitorios := transitorios }}",
            *chunked_defs("refs", refs, ref_lean, "CoLaw.Ref"),
            *build_byte_trie_defs(first),
            "",
            "/-- Single-pass O(N + M) kernel check of resolution, repealed articles, repealed numerales, and missing numerales. -/",
            f"theorem scan_eq : scanRefs articles refs = {{ misplaced := {lean_list(unresolved, pair, '(String × String)')}, repealed := {lean_list(repealed, pair, '(String × String)')}, repealedNums := {lean_list(repealed_nums, triple, '(String × String × String)')}, missingNums := {lean_list(missing_nums, triple, '(String × String × String)')} }} := by decide +kernel",
            "/-- Completeness of `duplicate_keys` and soundness of `keyTrie` (see `CoLaw.duplicates_complete`). -/",
            f"theorem dups_complete_eq : scanDups keyTrie.lookup articles = some {lean_list(duplicates, lambda d: f'({d[0]}, {d[1]})', '(Nat × Nat)')} := by decide +kernel",
            "/-- Every unresolved key maps to `none` in `keyTrie` and therefore occurs nowhere in `articles` (see `CoLaw.absent_of_scanDups`). -/",
            f"theorem unresolved_absent : ({lean_list(unres_keys, lean_str, 'String')} : List String).all (fun k => (keyTrie.lookup k).isNone) = true := by decide +kernel",
            "/-- Every listed `(later, earlier)` pair genuinely carries the same article key (see `CoLaw.isDuplicate_sound`). -/",
            f"theorem duplicates_sound : ({lean_list(duplicates, lambda d: f'({d[0]}, {d[1]})', '(Nat × Nat)')} : List (Nat × Nat)).all (isDuplicate (keys law)) = true := by decide +kernel",
            "",
            f"end CoLaw.Gen.{name}",
            "",
        ]
        out_path = GEN / f"{name}.lean"
        content = "\n".join(lines)
        if not out_path.exists() or out_path.read_text("utf-8") != content:
            out_path.write_text(content, encoding="utf-8")

        totals["laws"] += 1
        totals["articles"] += len(articles)
        totals["repealed_articles"] += sum(1 for a in articles if a["is_repealed"] == "true")
        totals["transitorios"] += len(transitorios)
        totals["units_with_hierarchy"] += sum(1 for u in articles + transitorios if section_path(u))
        totals["distinct_sections"] += len(sec_paths)
        totals["numerales"] += sum(len(parse_pipe_list(u.get("numerales", ""))) for u in articles + transitorios)
        totals["repealed_numerales_defined"] += sum(len(parse_pipe_list(u.get("repealed_numerales", ""))) for u in articles + transitorios)
        totals["literales"] += sum(len(parse_pipe_list(u.get("literales", ""))) for u in articles + transitorios)
        totals["paragrafos"] += sum(len(parse_pipe_list(u.get("paragrafos", ""))) for u in articles + transitorios)
        totals["references"] += len(refs)
        totals["intra_law_references"] += sum(1 for _, _, _, _, r in enriched if r["law_id"] == r["target_law_id"])
        totals["cross_law_references"] += sum(1 for _, _, _, _, r in enriched if r["law_id"] != r["target_law_id"])
        totals["numeral_checks"] += sum(len(cnums) for _, _, _, cnums in refs)
        totals["unresolved"] += len(unresolved)
        totals["repealed_targets"] += len(repealed)
        totals["repealed_numeral_targets"] += len(repealed_nums)
        totals["missing_numeral_targets"] += len(missing_nums)
        totals["duplicate_keys"] += len(duplicates)

    # Write root CoLaw.lean importing all generated modules
    root_lines = [
        "-- Generated by tools/generate.py. Do not edit by hand.",
        "import CoLaw.Basic",
        *[f"import CoLaw.Gen.{n}" for n in names],
        "",
        "namespace CoLaw",
        "",
        f"def statuteCount : Nat := {len(names)}",
        "",
        "end CoLaw",
        "",
    ]
    (ROOT / "CoLaw.lean").write_text("\n".join(root_lines), encoding="utf-8")

    # Export faults/*.csv
    FAULTS.mkdir(parents=True, exist_ok=True)
    for kind, rows in fault_rows.items():
        path = FAULTS / f"{kind}.csv"
        if rows:
            fieldnames = list(rows[0].keys())
        else:
            fieldnames = ["law_id", "unit_id", "source_article_key", "target_law_id", "cited_key"]
        with path.open("w", encoding="utf-8", newline="") as f:
            w = csv.DictWriter(f, fieldnames=fieldnames)
            w.writeheader()
            w.writerows(rows)

    (ROOT / "summary.json").write_text(
        json.dumps(dict(sorted(totals.items())), indent=2, ensure_ascii=False) + "\n",
        encoding="utf-8",
    )
    print(f"Generated {len(names)} Lean 4 modules in CoLaw/Gen/ and exported faults/ & summary.json:")
    print(json.dumps(dict(sorted(totals.items())), indent=2, ensure_ascii=False))


if __name__ == "__main__":
    main()
