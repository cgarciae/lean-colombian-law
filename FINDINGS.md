# Findings — Colombian Law in Lean 4

Machine-checked findings across **426 Colombian national statutes** (`24,924` permanent articles, `147` transitory articles, `7,868` substantive citations) and **13 formal Lean 4 proof modules** (**74 audited headline theorems**, core Lean `4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).

> **Interactive Explorer & Cliff Simulator:** https://cgarciae.github.io/lean-colombian-law/

---

## 1. Formal Statutory & Mathematical Findings (Level 2–3.5)

| # | Finding | Statute | What Lean 4 Proves | Verified Patch | Module |
| --- | --- | --- | --- | --- | --- |
| 1 | **ET Art. 241 `1,700 UVT` rounding micro-cliff (*error de salto*)** | Estatuto Tributario Art. 241 (Ley 2010/2019 Art. 34) | Because Congress rounded `19% × (1700 - 1090) = 115.90 UVT` up to `116 UVT`, a `+0.01 UVT` raise from `1,700.00` to `1,700.01 UVT` jumps tax by `+0.1028 UVT` (`1,028%` marginal rate), dropping net income by `-0.0928 UVT` (`[1700.01, 1700.13] UVT` dead zone). At `8,670` and `31,000 UVT`, rounding down by `0.10 UVT` makes total tax *strictly decrease* on a `+0.01 UVT` raise. | Exact continuous offsets (`115.90`, `787.90`, `2296.00`, `5901.00`, `10352.10` UVT) restore strict monotonicity of tax & net income everywhere. | [EstatutoTributario.lean](CoLaw/EstatutoTributario.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 2 | **Ley 2381 Art. 20 — 5 amplified whole-base FSP cliffs** | Ley 2381 de 2024 Art. 20 (Reforma Pensional) | Raising FSP rates (`1.5% → 1.8% → 2.5% → 2.8% → 3.0%`) while preserving whole-base application creates **5 strict net-pay cliffs** at `4, 7, 11, 19` SMMLV and `20 SMMLV + $1` (due to literal `≤ 20`). Crossing `11 SMMLV` drops net pay by **`-7.7%` of 1 SMMLV** instantly. Also proves exact `2.3 SMMLV` pillar conservation (`Colpensiones + ACCAI = cappedIbc`). | Marginal Ley 2381 FSP brackets over `[4, 25] SMMLV` prove `∀ s₁ < s₂, net s₁ < net s₂`. | [ReformaPensional2381.lean](CoLaw/ReformaPensional2381.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 3 | **Ley 100 / Ley 797 — 6 whole-base FSP cliffs** | Ley 100/1993 Art. 27 & Ley 797/2003 Art. 8 | Every one of the 6 statutory thresholds (`4, 16, 17, 18, 19, 20 SMMLV`) drops take-home pay on a `+$1 COP` raise (`∀ smmlv ≥ 100`). Crossing `4 SMMLV` drops net pay by `-4%` of 1 SMMLV instantly. | Marginal FSP brackets over `[4, 25] SMMLV` eliminate all 6 cliffs. | [SeguridadSocial.lean](CoLaw/SeguridadSocial.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 4 | **Auxilio de Transporte `2 SMMLV` payroll cliff** | Ley 15/1959 & CST | Earning `2 × SMMLV + $1 COP` drops the entire *Auxilio de Transporte* (`-$199,999 COP/mo` on the 2025 benchmark), creating an exact dead zone `(2 × SMMLV, 2 × SMMLV + auxTrans)`. | Linear 50% phase-out above `2 × SMMLV` eliminates the cliff (`∀ s₁ ≤ s₂, cash s₁ ≤ cash s₂`). | [PrestacionesCst.lean](CoLaw/PrestacionesCst.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 5 | **CST Art. 64 `10 SMMLV` severance cliff & 50% dead zone** | CST Art. 64 (Ley 789/2002 Art. 28) | Crossing `10 × SMMLV` by `+$1 COP` on an indefinite-term contract drops severance from `30 + 20·n` to `20 + 15·n` days for **every tenure** (`∀ extraYears`). In year 1, a worker must earn **`15 × SMMLV`** (+50% raise!) just to recover prior severance. | Marginal severance (`30/20` days on first `10 SMMLV`, `20/15` days on excess) restores strict monotonicity for all salaries and tenures. | [PrestacionesCst.lean](CoLaw/PrestacionesCst.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 6 | **Ley 2101 + Ley 2466 compounded labor cost (`+30.61%`) & Art. 6 plateau** | Ley 2101/2021 & Ley 2466/2025 (CST Arts. 160, 161, 179) | Combining the workweek drop (`48h → 42h`, `8/7`) with the Sunday surcharge hike (`75% → 100%`, `8/7`) scales hourly Sunday cost by an exact square **`64/49 (+30.61%)`** (and Sunday-night by `188/147`). Expanding night shift (`21:00 → 19:00`) triples night hours on `14:00–22:00` shifts (`1h → 3h`). Art. 6 creates a 2025→2026 productive-hour plateau (`42h = 42h`) for large employers (>50 workers). | — | [JornadaLey2101.lean](CoLaw/JornadaLey2101.lean), [ReformaLaboral2466.lean](CoLaw/ReformaLaboral2466.lean) |
| 7 | **Corte Constitucional C-197/2023 & Ley 2381 Art. 75 transition** | Ley 100 Art. 33 & Ley 2381 Arts. 32, 36, 75 | Proves the exact **`300`-week** women's pension divergence (`1,300 → 1,000` by 2036), the **`850`-week** child-credit floor (`50` weeks/child up to `3`, max `450`-week total reduction), and the exact **`150`-week** transition gender band (`[750, 899]` weeks). | — | [JurisprudenciaConstitucional.lean](CoLaw/JurisprudenciaConstitucional.lean) |
| 8 | **CGP Art. 321 appealability cliff & CPACA / Ley 1755 deadlines** | CGP Arts. 25/321, CPACA Arts. 14/83/164, Ley 1755/2015 | Proves exact total partition of *cuantías* (`≤ 40`, `(40, 150]`, `> 150 SMMLV`), the **`40 SMMLV + $1` appealability cliff** (*única* vs *doble instancia*), strict petition deadline hierarchy (`10 < 15 < 30` days, `2×` extension cap), and CPACA *caducidad* ordering (`3 < 4 < 24` months). | — | [ProcesalCpacaCgp.lean](CoLaw/ProcesalCpacaCgp.lean) |
| 9 | **ET Art. 336 deduction cap crossover & Constitutional quorums** | ET Art. 336 (Ley 2277/2022) & Constitución Arts. 145–153, 375 | Proves ET Art. 336 cap crossover shifted `73.4%` downward from `12,600 UVT` to **`3,350 UVT`**; proves the Senate 108-seat *Acto Legislativo* escalation gap (**28 votes** can pass 1ª vuelta vs **55 votes** required for 2ª vuelta) and universal `> 25%` floor (`4 * yes > total`). | — | [EstatutoTributario.lean](CoLaw/EstatutoTributario.lean), [ConstitucionAuditoria.lean](CoLaw/ConstitucionAuditoria.lean) |

---

## 2. Structural & Cross-Reference Audit Highlights (Level 1 — 426 Statutes)

Generated deterministically in [faults/](faults/) and kernel-verified across all 426 modules in [CoLaw/Gen/](CoLaw/Gen/):

- **Repealed / Inexequible Target Citations (`336` hits in [faults/repealed_targets.csv](faults/repealed_targets.csv))**:
  Active statutory articles across the compiled corpus still referencing repealed or *inexequible* articles.
- **Repealed Numeral Citations (`30` hits in [faults/repealed_numerales.csv](faults/repealed_numerales.csv))**:
  - `Estatuto Tributario` Art. 191 cites **repealed numerales `1, 2, 3`** of `Estatuto Tributario` Art. 207-2.
  - `Ley 142 de 1994` Art. 19 cites **repealed numeral `2`** of `Código de Comercio` Art. 457.
  - `Estatuto de Arbitraje` (Ley 1563/2012) Art. 118 cites **repealed numeral `12`** of `Estatuto del Consumidor` (Ley 1480/2011) Art. 43.
- **Missing Numeral & Numbering Defects (`20` hits in [faults/missing_numerales.csv](faults/missing_numerales.csv))**:
  - `Código Penal` (Ley 599/2000) **Art. 104** (*Circunstancias de agravación del homicidio*, as amended by Ley 2197/2022 Art. 8) resets its numeral sequence after numeral `7` back to `1, 2, 3, 4, 5` instead of `8, 9, 10, 11, 12` in the Secretaría del Senado text — stranding `Código Penal` Art. 104B (*feminicidio agravado*) and `Código de Procedimiento Penal` Art. 35 citing numerales `8, 9, 10`.
- **Duplicate Article Keys (`115` hits in [faults/duplicate_keys.csv](faults/duplicate_keys.csv))**:
  - Includes genuine statutory duplicate article keys in the `Estatuto Tributario` enacted across separate tax reforms: **`485-1`**, **`512-22`**, and **`623-2`**.
- **Unresolved Citations (`104` hits in [faults/unresolved.csv](faults/unresolved.csv))**:
  - Includes source-hyperlinking defects in Secretaría del Senado where `Código de Procedimiento Penal` (Ley 906/2004) Art. 314 links `"C.P."` to `constitucion_politica_1991.html#397` / `#404` / `#104-a` (which belong to the *Código Penal*, as the Constitution has only 380 permanent articles).

> **Note on verification layers:** Level-1 flags in `faults/*.csv` certify exact structural mismatches in the compiled dataset; human legal audit distinguishes enacted legislative drafting defects from database transcription/hyperlinking artifacts. Always consult the official *Diario Oficial* and *Corte Constitucional* rulings.
