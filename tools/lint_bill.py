#!/usr/bin/env python3
"""
Pre-publication legislative bill linter for Colombian national legislation.
Simulates repealing or deleting articles/numerales across all compiled statutes
in data/*.csv and flags every intra-law and cross-law citation that would break
if the bill were enacted without conforming amendments.

The Python CLI excludes outgoing citations from permanent articles removed by
the same bill. This corpus-level filtering is not part of CoLaw.BillLinter's
Lean proofs or the browser linter.

Usage:
  python3 tools/lint_bill.py --self-test
  python3 tools/lint_bill.py examples/bills/reforma_ejemplo.json
Standard library only.
"""
import argparse
import csv
import json
import sys
from collections import defaultdict
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent
DATA = ROOT / "data"


def load_corpus():
    laws = {}
    with (DATA / "laws.csv").open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            laws[r["law_id"]] = r

    units = {}
    with (DATA / "units.csv").open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            if r["unit_kind"] != "article":
                continue
            k = (r["law_id"], r["article_key"])
            if k not in units:
                units[k] = {
                    "repealed": r["is_repealed"] == "true",
                    "numerales": set(x for x in r["numerales"].split("|") if x),
                    "repealed_numerales": set(x for x in r["repealed_numerales"].split("|") if x),
                }

    refs_by_target = defaultdict(list)
    with (DATA / "references.csv").open(encoding="utf-8", newline="") as f:
        for r in csv.DictReader(f):
            refs_by_target[(r["target_law_id"], r["cited_key"])].append(r)

    return laws, units, refs_by_target


def lint_bill(bill: dict, laws: dict, units: dict, refs_by_target: dict) -> dict:
    broken = []
    # The scraper already excludes citations from repealed source units. Filter
    # sources removed by this bill using the same permanent-article scope as
    # load_corpus; unsupported or unknown sources must retain their citations.
    removed_sources = {
        (op["law_id"], str(op["article_key"]))
        for op in bill.get("operations", [])
        if op.get("op") in ("repeal_article", "delete_article")
        and (op["law_id"], str(op["article_key"])) in units
    }

    def surviving_refs(refs):
        for ref in refs:
            source_key = (ref["law_id"], ref["source_article_key"])
            if source_key not in removed_sources:
                yield ref

    for op in bill.get("operations", []):
        kind = op["op"]
        target_law = op["law_id"]
        art_key = str(op["article_key"])
        num = str(op.get("numeral", "")) if op.get("numeral") is not None else ""
        incoming = refs_by_target.get((target_law, art_key), [])
        u = units.get((target_law, art_key))

        if kind in ("repeal_article", "delete_article"):
            # Only newly broken if the target was currently active
            if u and not u["repealed"]:
                for r in surviving_refs(incoming):
                    broken.append({
                        "severity": "error",
                        "op": kind,
                        "target": f"{target_law} Art. {art_key}",
                        "citing_law": r["law_id"],
                        "citing_article": r["source_article_key"],
                        "cross_law": r["law_id"] != target_law,
                        "reason": f"Cites active {target_law} Art. {art_key}, which this bill would {kind.replace('_', ' ')}",
                    })
        elif kind == "repeal_numeral":
            if u and not u["repealed"] and num in u["numerales"]:
                for r in surviving_refs(incoming):
                    cnums = [x for x in r.get("cited_numerales", "").split("|") if x]
                    if num in cnums:
                        broken.append({
                            "severity": "error",
                            "op": kind,
                            "target": f"{target_law} Art. {art_key} num. {num}",
                            "citing_law": r["law_id"],
                            "citing_article": r["source_article_key"],
                            "cross_law": r["law_id"] != target_law,
                            "reason": f"Cites active numeral {num} of {target_law} Art. {art_key}",
                        })

    affected_laws = sorted({b["citing_law"] for b in broken})
    return {
        "bill_title": bill.get("title", "Untitled bill"),
        "operations_count": len(bill.get("operations", [])),
        "newly_broken_citations": len(broken),
        "cross_law_breakages": sum(1 for b in broken if b["cross_law"]),
        "affected_laws": affected_laws,
        "breakages": broken,
    }


def self_test():
    laws, units, refs = load_corpus()
    # 1. Empty bill must produce 0 breakages
    res_empty = lint_bill({"title": "Empty", "operations": []}, laws, units, refs)
    assert res_empty["newly_broken_citations"] == 0

    # 2. Repealing Estatuto Tributario Art. 241 must flag live citations across the corpus
    res_et241 = lint_bill(
        {"title": "Test repeal ET 241", "operations": [{"op": "repeal_article", "law_id": "estatuto-tributario", "article_key": "241"}]},
        laws, units, refs,
    )
    assert res_et241["newly_broken_citations"] > 0, "Expected live references to ET Art. 241"

    # 3. Repealing Constitución Política Art. 86 (Acción de Tutela) must flag cross-law references
    res_cp86 = lint_bill(
        {"title": "Test repeal CP 86", "operations": [{"op": "repeal_article", "law_id": "constitucion-politica-1991", "article_key": "86"}]},
        laws, units, refs,
    )
    assert res_cp86["cross_law_breakages"] > 0, "Expected cross-law references to Constitution Art. 86"

    # 4. Removing a source must suppress its citations for every supported target
    # operation, regardless of operation order. Same-number articles in another
    # law and transitory sources must remain in the report.
    sample_units = {
        ("law-a", "10"): {"repealed": False, "numerales": {"1"}},
        ("law-b", "10"): {"repealed": False, "numerales": set()},
        ("law-target", "5"): {"repealed": False, "numerales": {"1"}},
    }
    sample_refs = {
        ("law-target", "5"): [
            {"law_id": "law-a", "source_article_key": "10", "cited_numerales": "1"},
            {"law_id": "law-b", "source_article_key": "10", "cited_numerales": "1"},
            {"law_id": "law-a", "source_article_key": "transitorio-10", "cited_numerales": "1"},
        ]
    }
    for target_kind in ("repeal_article", "delete_article", "repeal_numeral"):
        target_op = {"op": target_kind, "law_id": "law-target", "article_key": "5"}
        if target_kind == "repeal_numeral":
            target_op["numeral"] = "1"
        baseline = lint_bill({"operations": [target_op]}, {}, sample_units, sample_refs)
        assert baseline["newly_broken_citations"] == 3, target_kind
        for source_kind in ("repeal_article", "delete_article"):
            # Integer article keys are accepted by the CLI too.
            source_op = {"op": source_kind, "law_id": "law-a", "article_key": 10}
            for ops in ([source_op, target_op], [target_op, source_op]):
                result = lint_bill({"operations": ops}, {}, sample_units, sample_refs)
                assert result["newly_broken_citations"] == 2, (source_kind, target_kind)
                assert [(b["citing_law"], b["citing_article"]) for b in result["breakages"]] == [
                    ("law-b", "10"), ("law-a", "transitorio-10"),
                ]

        # Removing a numeral does not remove all citations in its source article.
        # Unknown/transitory source operations are outside the loaded target scope.
        for source_op in (
            {"op": "repeal_numeral", "law_id": "law-a", "article_key": "10", "numeral": "1"},
            {"op": "delete_article", "law_id": "law-a", "article_key": "transitorio-10"},
        ):
            result = lint_bill({"operations": [source_op, target_op]}, {}, sample_units, sample_refs)
            assert result["breakages"] == baseline["breakages"], (source_op, target_kind)

    print(
        f"Self-test passed across {len(laws)} statutes: "
        f"ET Art. 241 repeal flags {res_et241['newly_broken_citations']} citations; "
        f"CP Art. 86 repeal flags {res_cp86['newly_broken_citations']} citations "
        f"({res_cp86['cross_law_breakages']} cross-law across {len(res_cp86['affected_laws'])} statutes); "
        "co-repeal source filtering passed."
    )


def main():
    ap = argparse.ArgumentParser(description="Lint a proposed Colombian legislative bill against compiled citations")
    ap.add_argument("bill_json", nargs="?", help="Path to bill JSON file")
    ap.add_argument("--self-test", action="store_true", help="Run built-in verification tests")
    ap.add_argument("--json", action="store_true", help="Output raw JSON")
    args = ap.parse_args()

    if args.self_test:
        self_test()
        return

    if not args.bill_json:
        ap.error("Provide a bill JSON path or --self-test")

    laws, units, refs = load_corpus()
    bill = json.loads(Path(args.bill_json).read_text("utf-8"))
    report = lint_bill(bill, laws, units, refs)

    if args.json:
        print(json.dumps(report, indent=2, ensure_ascii=False))
        return

    print(f"Bill: {report['bill_title']}")
    print(f"Operations: {report['operations_count']} | Newly broken citations: {report['newly_broken_citations']} ({report['cross_law_breakages']} cross-law across {len(report['affected_laws'])} statutes)")
    for b in report["breakages"][:25]:
        tag = "CROSS-LAW" if b["cross_law"] else "INTRA-LAW"
        print(f"  [{tag}] {b['citing_law']} Art. {b['citing_article']} -> {b['target']}")
    if len(report["breakages"]) > 25:
        print(f"  ... and {len(report['breakages']) - 25} more.")


if __name__ == "__main__":
    main()
