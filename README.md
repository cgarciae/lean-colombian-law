# Colombian Law in Lean 4 (`lean-colombian-law`)

[![Lean 4 CI](https://github.com/cgarciae/lean-colombian-law/actions/workflows/lean.yml/badge.svg)](https://github.com/cgarciae/lean-colombian-law/actions/workflows/lean.yml)

Machine-checked **structural compilation of 67 Colombian national statutes** paired with **9 formal Lean 4 proof modules** (core Lean `4.36.0` only — no Mathlib, zero `sorry`, zero `native_decide`, standard axioms only, checked automatically via [Audit.lean](Audit.lean) and [tools/audit.sh](tools/audit.sh)).

Inspired by [`CoyStan/lean-mexican-law`](https://github.com/CoyStan/lean-mexican-law). See [FINDINGS.md](FINDINGS.md) for the full table of verified mathematical and structural findings.

---

## At a Glance

| Metric | Value | Source |
| --- | --- | --- |
| **Statutes compiled in Lean 4** | **67** national statutes (1991 Constitution, 22 active National Codes, 12 National *Estatutos*, and 32 landmark organic, statutory, tax, labor, and social security laws) | [data/laws.csv](data/laws.csv) |
| **Structural units & AST** | **19,178** permanent articles (`19,166` with `Libro/Título/Capítulo/Sección` AST paths), **134** transitorios, **13,363** numerales, **5,024** literales, **4,939** parágrafos, **1,315** repealed/inexequible articles | [data/units.csv](data/units.csv) |
| **Kernel-verified citations** | **6,088** (**3,054** intra-law + **3,034** cross-law) + **470** numeral-level checks | [data/references.csv](data/references.csv) |
| **Structural audit flags** | **307** citations to repealed/inexequible articles · **29** citations to repealed numerales · **17** missing-numeral hits · **18** duplicate article keys · **63** unresolved targets | [faults/](faults/) |
| **Formal proof modules** | **9** core & statutory proof modules + **67** generated per-statute modules (**76 total**) | [CoLaw/](CoLaw/) |
| **Official data source** | Secretaría del Senado de la República de Colombia (`secretariasenado.gov.co/senado/basedoc/`, updated Nov 30, 2026 / *Diario Oficial* 53.698) | [data/provenance.json](data/provenance.json) |

---

## Formal Proof Modules

| Module | Colombian Law Scope | What Lean 4 Certifies |
| --- | --- | --- |
| [Basic.lean](CoLaw/Basic.lean) | Core engine & meta-theory | Single-pass `O(N + M)` `scanRefs`, UTF-8 `ByteTrie` + `scanDups`, and 6 induction proofs (`resolved_of_not_misplaced`, `all_refs_resolved_of_nil`, `absent_of_scanDups`, `duplicates_complete`, `keys_unique_of_scanDups_nil`, `isDuplicate_sound`). |
| [Mutation.lean](CoLaw/Mutation.lean) | Verifier negative tests | 7 mutation theorems proving deleted articles, repealed articles, repealed numerales, missing numerales, duplicate keys, and corrupted tries are always caught. |
| [JornadaLey2101.lean](CoLaw/JornadaLey2101.lean) | Ley 2101/2021 & CST Art. 161 (Ley 2466/2025) | Monotonic `48 → 42h` reduction, `8/7` (`+14.29%`) hourly wage appreciation, **Art. 6 large-employer zero-reduction plateau** (`44 - 2 = 42` in 2025 vs `42 - 0 = 42` in 2026), and 5-day vs 6-day flexible schedule feasibility. |
| [PrestacionesCst.lean](CoLaw/PrestacionesCst.lean) | CST Art. 64 & Auxilio de Transporte | Universal **`2 SMMLV` Auxilio de Transporte cliff & dead zone**; universal **`10 SMMLV` CST Art. 64 severance cliff** across all tenures (`∀ extraYears`) and its **50% year-1 dead zone** (`[10, 15) SMMLV`). |
| [SeguridadSocial.lean](CoLaw/SeguridadSocial.lean) | Ley 100/1993 Art. 27, Ley 797/2003, CST Art. 132 | Universal **6-cliff theorem** for *Fondo de Solidaridad Pensional* (`4, 16, 17, 18, 19, 20 SMMLV` whole-base jumps), `4 SMMLV` dead zone, and *Salario Integral* `25 SMMLV` IBC cap crossover (`250/7 ≈ 35.71 SMMLV`). |
| [EstatutoTributario.lean](CoLaw/EstatutoTributario.lean) | ET Art. 241 (Ley 2010/2019) & Art. 336 (Ley 2277/2022) | Discovers and proves the **`1,700 UVT` rounding micro-cliff** (`+0.01 UVT` → `+0.1028 UVT` tax spike, `1,028%` marginal rate), taxpayer-favorable dips at `8,670` and `31,000 UVT`, and exact Art. 336 cap crossover at **`3,350 UVT`**. |
| [ConstitucionAuditoria.lean](CoLaw/ConstitucionAuditoria.lean) | Constitución Política (1991) | Linked to compiled `L_constitucion_politica_1991` (zero duplicate keys, 380+ permanent & 60+ transitory articles); Arts. 145/146/151/153/375 quorum hierarchy; Senate 108-seat *Acto Legislativo* `28 → 55` vote escalation gap; Art. 86 Tutela 10-day deadline. |
| [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) | Verified Before/After patches | 6 universal theorems proving continuous phase-outs and marginal brackets eliminate the Auxilio de Transporte cliff, all 6 FSP cliffs, the ET Art. 241 `1,700 UVT` micro-cliff, and the CST Art. 64 severance cliff. |
| [BillLinter.lean](CoLaw/BillLinter.lean) | Pre-publication bill linter | Formal `lintBill` simulator in Lean 4 + replays of real Colombian breakages (`ET Art. 191 → Art. 207-2` and `Ley 142 Art. 19 → C.Co. Art. 457`). |

---

## What Lean Proves — and What It Does Not

| Layer | What the Lean 4 kernel certifies | What remains outside Lean |
| --- | --- | --- |
| **Level 1 (67 generated modules)** | Every `scan_eq`, `dups_complete_eq`, `unresolved_absent`, and `duplicates_sound` result matches `data/*.csv` with zero missed duplicates or hidden keys. | Distinguishing enacted legislative drafting defects from official database transcription/hyperlinking artifacts. |
| **Level 2–3 (statutory arithmetic)** | Exact universal properties (`∀`) and counterexamples of the encoded statutory formulas (brackets, caps, cliffs, dead zones, transition convergence). | Judicial modulation by the *Corte Constitucional* (e.g., *exequibilidad condicionada*), *Consejo de Estado*, or DIAN regulatory decrees. |
| **Verified patches** | Mathematical monotonicity and cliff elimination of proposed statutory reforms. | Fiscal and macroeconomic policy trade-offs between alternative legislative designs. |

> **Not legal advice:** Nothing in this repository constitutes legal, tax, labor, or compliance advice, nor an official determination of *vigencia*. Always consult the *Diario Oficial* of Colombia, *Corte Constitucional* jurisprudence, and qualified Colombian legal counsel.

---

## Quickstart & Reproducibility

Requires [elan](https://github.com/leanprover/elan) (pins `leanprover/lean4:v4.36.0`) and Python 3.11+ (standard library only, no `pip install`, no Mathlib).

```bash
# 1. Build all 9 formal proof modules (~5 s)
lake build CoLaw.Basic CoLaw.Mutation CoLaw.JornadaLey2101 CoLaw.PrestacionesCst \
  CoLaw.SeguridadSocial CoLaw.EstatutoTributario CoLaw.ConstitucionAuditoria \
  CoLaw.ParchesVerificados CoLaw.BillLinter

# 2. Build & kernel-verify all 67 compiled Colombian statute modules (~35 s)
lake build CoLaw

# 3. Run the automated axiom & trust-minimization audit (#print axioms)
bash tools/audit.sh

# 4. Run the pre-publication legislative bill linter across all 67 statutes (<1 s)
python3 tools/lint_bill.py --self-test
python3 tools/lint_bill.py examples/bills/reforma_ejemplo.json

# 5. Re-scrape official Secretaría del Senado HTML and deterministically regenerate Lean modules
python3 tools/scrape_senado.py --workers 8
python3 tools/generate.py
```

---

## License

- Lean 4 code (`CoLaw/`, `Audit.lean`) and Python scripts (`tools/`): **MIT License** ([LICENSE](LICENSE)).
- Compiled structural datasets (`data/*.csv`, `faults/*.csv`, `summary.json`, `FINDINGS.md`): **CC0 1.0 Universal** ([DATA-LICENSE.md](DATA-LICENSE.md)). No editorial annotations from third parties are redistributed.
