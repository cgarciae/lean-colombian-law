# Colombian Law in Lean 4 (`lean-colombian-law`)

[![Lean 4 CI](https://github.com/cgarciae/lean-colombian-law/actions/workflows/lean.yml/badge.svg)](https://github.com/cgarciae/lean-colombian-law/actions/workflows/lean.yml)

> **Interactive Explorer, Cliff Simulator & Live Bill Linter:** [cgarciae.github.io/lean-colombian-law](https://cgarciae.github.io/lean-colombian-law/) · **Plain findings table:** [FINDINGS.md](FINDINGS.md)

Machine-checked **structural compilation of 426 Colombian national statutes** paired with **13 formal Lean 4 proof modules** (**439 total Lean 4 modules**, core Lean `4.36.0` only — no Mathlib, zero `sorry`, zero `native_decide`, standard axioms only, checked automatically via [Audit.lean](Audit.lean) and [tools/audit.sh](tools/audit.sh)).

Inspired by [`CoyStan/lean-mexican-law`](https://github.com/CoyStan/lean-mexican-law).

---

## At a Glance

| Metric | Value | Source |
| --- | --- | --- |
| **Statutes compiled in Lean 4** | **426** national statutes (1991 Constitution, **100%** of active National Codes & *Estatutos*, **100%** of *Leyes Estatutarias*, **100%** of *Leyes Orgánicas*, **100%** of *Actos Legislativos*, **100%** of 2024–2026 National Laws, plus landmark 1992–2023 statutes) | [data/laws.csv](data/laws.csv) |
| **Structural units & AST** | **24,924** permanent articles (`21,963` with `Libro/Título/Capítulo/Sección` AST paths), **147** transitorios, **17,899** numerales, **6,519** literales, **7,506** parágrafos, **1,518** repealed/inexequible articles | [data/units.csv](data/units.csv) |
| **Kernel-verified citations** | **7,868** (**3,321** intra-law + **4,547** cross-law) + **582** numeral-level checks | [data/references.csv](data/references.csv) |
| **Structural audit flags** | **336** repealed/inexequible targets · **30** repealed numerales · **20** missing numerales · **115** duplicate article keys · **104** unresolved targets | [faults/](faults/) |
| **Formal proof modules** | **13** core, statutory, jurisprudence, procedural, linter & patch modules (**74 audited headline theorems**) + **426** per-statute modules (**439 total**) | [CoLaw/](CoLaw/) |
| **Official data source** | Secretaría del Senado de la República de Colombia (`secretariasenado.gov.co/senado/basedoc/`, updated Nov 30, 2026 / *Diario Oficial* 53.698) | [data/provenance.json](data/provenance.json) |

---

## Formal Proof Modules

| Module | Colombian Law Scope | What Lean 4 Certifies |
| --- | --- | --- |
| [Basic.lean](CoLaw/Basic.lean) | Core engine & meta-theory | Single-pass `O(N + M)` `scanRefs`, UTF-8 `ByteTrie` + `scanDups`, and 6 induction proofs (`resolved_of_not_misplaced`, `all_refs_resolved_of_nil`, `absent_of_scanDups`, `duplicates_complete`, `keys_unique_of_scanDups_nil`, `isDuplicate_sound`). |
| [Mutation.lean](CoLaw/Mutation.lean) | Verifier negative tests | 7 mutation theorems proving deleted articles, repealed articles, repealed numerales, missing numerales, duplicate keys, and corrupted tries are always caught. |
| [EstatutoTributario.lean](CoLaw/EstatutoTributario.lean) | ET Art. 241 (Ley 2010/2019) & Art. 336 (Ley 2277/2022) | Discovers and proves the **`1,700 UVT` rounding micro-cliff** (`+0.01 UVT` → `+0.1028 UVT` tax spike, `1,028%` marginal rate), taxpayer-favorable dips at `8,670` and `31,000 UVT`, and exact Art. 336 cap crossover at **`3,350 UVT`**. |
| [PrestacionesCst.lean](CoLaw/PrestacionesCst.lean) | CST Art. 64 & Auxilio de Transporte | Universal **`2 SMMLV` Auxilio de Transporte cliff & dead zone**; universal **`10 SMMLV` CST Art. 64 severance cliff** across all tenures (`∀ extraYears`) and its **50% year-1 dead zone** (`[10, 15) SMMLV`). |
| [SeguridadSocial.lean](CoLaw/SeguridadSocial.lean) | Ley 100/1993 Art. 27, Ley 797/2003, CST Art. 132 | Universal **6-cliff theorem** for *Fondo de Solidaridad Pensional* (`4, 16, 17, 18, 19, 20 SMMLV` whole-base jumps), `4 SMMLV` dead zone, and *Salario Integral* `25 SMMLV` IBC cap crossover (`250/7 ≈ 35.71 SMMLV`). |
| [ReformaPensional2381.lean](CoLaw/ReformaPensional2381.lean) | Ley 2381 de 2024 (Reforma Pensional) | Exact **`2.3 SMMLV` pillar conservation** (Colpensiones + ACCAI), `75%/25%` contribution split, **5 amplified whole-base FSP cliffs** in Art. 20 (up to `-7.7%` of 1 SMMLV at `11 SMMLV` + exact `≤ 20` boundary nuance), and Art. 32 women's weeks schedule (`1,300 → 1,000`). |
| [JornadaLey2101.lean](CoLaw/JornadaLey2101.lean) | Ley 2101/2021 & CST Art. 161 | Monotonic `48 → 42h` reduction, exact `8/7` (`+14.29%`) hourly wage appreciation, **Art. 6 large-employer zero-reduction plateau** (`44 - 2 = 42` in 2025 vs `42 - 0 = 42` in 2026), and 5-day vs 6-day flexible schedule feasibility. |
| [ReformaLaboral2466.lean](CoLaw/ReformaLaboral2466.lean) | Ley 2466 de 2025 (CST Arts. 160 & 179) | Night shift expansion (`21:00 → 19:00`, tripling evening-shift night hours), Sunday surcharge transition (`75% → 80% → 90% → 100%`), and exact **`64/49 (+30.61%)`** compounded Ley 2101 + Ley 2466 Sunday hourly cost ratio. |
| [ConstitucionAuditoria.lean](CoLaw/ConstitucionAuditoria.lean) | Constitución Política (1991) | Linked to compiled `L_constitucion_politica_1991` (zero duplicate keys, 380+ permanent & 60+ transitory articles); Arts. 145/146/151/153/375 quorum hierarchy; Senate 108-seat *Acto Legislativo* `28 → 55` vote escalation gap; Art. 86 Tutela 10-day deadline. |
| [ProcesalCpacaCgp.lean](CoLaw/ProcesalCpacaCgp.lean) | CGP (Ley 1564/2012), CPACA & Ley 1755/2015 | CGP Art. 25 exact *cuantía* partition, Art. 321 **`40 SMMLV + $1` appealability cliff** (*única* vs *doble instancia*), Ley 1755 petition deadlines (`10 < 15 < 30` days, `2×` cap), and CPACA Art. 83/164 *caducidad* ordering. |
| [JurisprudenciaConstitucional.lean](CoLaw/JurisprudenciaConstitucional.lean) | Corte Constitucional Divergences (Level 3.5) | Sentencia C-197/2023 **`300`-week** divergence vs literal Ley 100 Art. 33, Ley 2381 Art. 36 child-credit **`850`-week floor** (`450`-week max reduction), and Art. 75 transition **`150`-week** gender band (`750` vs `900` weeks). |
| [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) | Verified Before/After patches | Universal monotonicity proofs eliminating the Auxilio de Transporte cliff, all 6 Ley 797 FSP cliffs, all 5 Ley 2381 Art. 20 FSP cliffs, the ET Art. 241 `1,700 UVT` micro-cliff, and the CST Art. 64 severance cliff. |
| [BillLinter.lean](CoLaw/BillLinter.lean) | Pre-publication bill linter | Formal `lintBill` simulator in Lean 4 + replays of real Colombian breakages (`ET Art. 191 → Art. 207-2` and `Ley 142 Art. 19 → C.Co. Art. 457`). |

---

## Quickstart & Reproducibility

Requires [elan](https://github.com/leanprover/elan) (pins `leanprover/lean4:v4.36.0`) and Python 3.11+ (standard library only, no `pip install`, no Mathlib).

```bash
# 1. Build all 13 formal proof modules (~6 s)
lake build CoLaw.Basic CoLaw.Mutation CoLaw.JornadaLey2101 CoLaw.PrestacionesCst \
  CoLaw.SeguridadSocial CoLaw.EstatutoTributario CoLaw.ConstitucionAuditoria \
  CoLaw.ReformaPensional2381 CoLaw.ReformaLaboral2466 CoLaw.ProcesalCpacaCgp \
  CoLaw.JurisprudenciaConstitucional CoLaw.ParchesVerificados CoLaw.BillLinter

# 2. Build & kernel-verify all 426 compiled Colombian statute modules (~50 s)
lake build CoLaw

# 3. Run the automated axiom & trust-minimization audit (#print axioms)
bash tools/audit.sh

# 4. Run the pre-publication legislative bill linter across all 426 statutes (<1 s)
python3 tools/lint_bill.py --self-test
python3 tools/lint_bill.py examples/bills/reforma_ejemplo.json

# 5. Re-crawl Secretaría del Senado (supports --years 1992-2026 for full archive) & regenerate
python3 tools/scrape_senado.py --workers 12 --years 2024-2026
python3 tools/generate.py
python3 tools/export_site_data.py
```

---

## License & Disclaimer

- **Not legal advice:** Nothing in this repository or its interactive web explorer constitutes legal, tax, labor, or compliance advice, nor an official determination of *vigencia*. Always consult the *Diario Oficial* of Colombia and *Corte Constitucional* jurisprudence.
- Lean 4 code (`CoLaw/`, `Audit.lean`) and Python scripts (`tools/`): **MIT License** ([LICENSE](LICENSE)).
- Compiled structural datasets (`data/*.csv`, `faults/*.csv`, `summary.json`, `site/site-data.json`, `FINDINGS.md`): **CC0 1.0 Universal** ([DATA-LICENSE.md](DATA-LICENSE.md)). No editorial annotations from third parties are redistributed.
