# Findings — Colombian Law in Lean 4

Machine-checked findings across **67 Colombian national statutes** (`19,178` permanent articles, `134` transitory articles, `6,088` substantive citations) and **9 formal Lean 4 proof modules** (core Lean `4.36.0`, zero Mathlib, zero `sorry`, zero `native_decide`, standard axioms only).

---

## 1. Formal Statutory & Mathematical Findings (Level 2–3)

| # | Finding | Statute | What Lean 4 Proves | Verified Patch | Module |
| --- | --- | --- | --- | --- | --- |
| 1 | **ET Art. 241 `1,700 UVT` rounding micro-cliff (*error de salto*)** | Estatuto Tributario Art. 241 (Ley 2010/2019 Art. 34) | Because Congress rounded `19% × (1700 - 1090) = 115.90 UVT` up to `116 UVT`, a `+0.01 UVT` raise from `1,700.00` to `1,700.01 UVT` jumps tax by `+0.1028 UVT` (`1,028%` marginal rate), dropping net income by `-0.0928 UVT` with a dead zone `[1700.01, 1700.13] UVT`. Conversely, at `8,670 UVT` and `31,000 UVT`, rounding down by `0.10 UVT` makes total tax *strictly decrease* on a `+0.01 UVT` raise. | Exact continuous offsets (`115.90`, `787.90`, `2296.00`, `5901.00`, `10352.10` UVT) restore strict monotonicity of tax & net income everywhere. | [EstatutoTributario.lean](CoLaw/EstatutoTributario.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 2 | **Fondo de Solidaridad Pensional — 6 whole-base cliffs** | Ley 100/1993 Art. 27 & Ley 797/2003 Art. 8 | Because FSP percentages (`1.0%, 1.2%, 1.4%, 1.6%, 1.8%, 2.0%`) apply to the **entire IBC** rather than marginally, **every single one** of the 6 statutory thresholds (`4, 16, 17, 18, 19, 20 SMMLV`) drops take-home pay on a `+$1 COP` raise (`∀ smmlv ≥ 100`). Crossing `4 SMMLV` creates an instant `-4% of 1 SMMLV` drop. | Marginal FSP brackets over `[4, 25] SMMLV` prove `∀ s₁ < s₂, net s₁ < net s₂`. | [SeguridadSocial.lean](CoLaw/SeguridadSocial.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 3 | **Auxilio de Transporte `2 SMMLV` payroll cliff** | Ley 15/1959 & CST | Earning `2 × SMMLV + $1 COP` drops the entire *Auxilio de Transporte* (`-$199,999 COP/mo` on the 2025 benchmark), creating an exact dead zone `(2 × SMMLV, 2 × SMMLV + auxTrans)` proven universally (`∀ smmlv auxTrans`). | Linear 50% phase-out above `2 × SMMLV` preserves low-income benefits and eliminates the cliff (`∀ s₁ ≤ s₂, cash s₁ ≤ cash s₂`). | [PrestacionesCst.lean](CoLaw/PrestacionesCst.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 4 | **CST Art. 64 `10 SMMLV` severance cliff & 50% dead zone** | CST Art. 64 (Ley 789/2002 Art. 28) | Crossing `10 × SMMLV` by `+$1 COP` on an indefinite-term contract drops severance from `30 + 20·n` days to `20 + 15·n` days for **every tenure** (`∀ extraYears`). In year 1, a worker must earn **`15 × SMMLV`** (+50% raise!) just to recover the severance they had at `10 × SMMLV - 1`. | Marginal severance formula (`30/20` days on first `10 SMMLV`, `20/15` days on excess) restores strict monotonicity for all salaries and tenures. | [PrestacionesCst.lean](CoLaw/PrestacionesCst.lean), [ParchesVerificados.lean](CoLaw/ParchesVerificados.lean) |
| 5 | **Ley 2101 Art. 6 large-employer zero-reduction plateau (2025 → 2026)** | Ley 2101/2021 Arts. 3, 4, 6; CST Art. 161 (Ley 2466/2025 Art. 11) | Weekly hours drop monotonically `48 → 47 → 46 → 44 → 42`, appreciating hourly wages by an exact factor of `8/7` (`+14.29%`). However, because Art. 6 exonerates employers with `> 50` workers from Ley 50/1990 Art. 21 (`2h/week` recreation) exclusively upon hitting `42h`, net productive hours plateau at **`42h` in both 2025 (`44 - 2`) and 2026 (`42 - 0`)**. | — | [JornadaLey2101.lean](CoLaw/JornadaLey2101.lean) |
| 6 | **ET Art. 336 deduction cap crossover shift** | Estatuto Tributario Art. 336 (Ley 2277/2022 Art. 7) | The dual ceiling `min(40% × netIncome, 1340 UVT)` switches from percentage-bound to cap-bound at exact crossover **`3,350 UVT`** (down `73.4%` from the pre-2022 `12,600 UVT` crossover under the `5,040 UVT` cap). | — | [EstatutoTributario.lean](CoLaw/EstatutoTributario.lean) |
| 7 | **Constitutional Acto Legislativo quorum escalation gap** | Constitución Política (1991) Arts. 145, 146, 151, 153, 375 | In the 108-seat Senate, an *Acto Legislativo* can legally pass 1ª vuelta (*mayoría simple* at minimum decisive quorum 55) with **28 votes** (`25.9%`), yet constitutionally requires **55 votes** (*mayoría absoluta*) to survive 2ª vuelta. Universal floor: no law can pass with `≤ 25%` of chamber membership (`4 * yes > total`). | — | [ConstitucionAuditoria.lean](CoLaw/ConstitucionAuditoria.lean) |

---

## 2. Structural & Cross-Reference Audit Highlights (Level 1 — 67 Statutes)

Generated deterministically in [faults/](faults/) and kernel-verified across all 67 modules in [CoLaw/Gen/](CoLaw/Gen/):

- **Repealed / Inexequible Target Citations (`307` raw hits in [faults/repealed_targets.csv](faults/repealed_targets.csv))**:
  Active statutory articles still citing repealed or *inexequible* articles across the Código Civil, Estatuto Tributario, Código de Comercio, and procedural codes.
- **Repealed Numeral Citations (`29` hits in [faults/repealed_numerales.csv](faults/repealed_numerales.csv))**:
  - `Estatuto Tributario` Art. 191 still cites **repealed numerales `1, 2, 3`** of `Estatuto Tributario` Art. 207-2.
  - `Ley 142 de 1994` Art. 19 still cites **repealed numeral `2`** of `Código de Comercio` Art. 457.
  - `Estatuto de Arbitraje` (Ley 1563/2012) Art. 118 still cites **repealed numeral `12`** of `Estatuto del Consumidor` (Ley 1480/2011) Art. 43.
- **Missing Numeral & Numbering Defects (`17` hits in [faults/missing_numerales.csv](faults/missing_numerales.csv))**:
  - `Código Penal` (Ley 599/2000) **Art. 104** (*Circunstancias de agravación del homicidio*, as amended by Ley 2197/2022 Art. 8) resets its numeral sequence after numeral `7` back to `1, 2, 3, 4, 5` instead of `8, 9, 10, 11, 12` in the Secretaría del Senado text — leaving `Código Penal` Art. 104B (*feminicidio agravado*) and `Código de Procedimiento Penal` Art. 35 citing numerales `8, 9, 10`!
- **Duplicate Article Keys (`18` hits in [faults/duplicate_keys.csv](faults/duplicate_keys.csv))**:
  - `Estatuto Tributario` carries genuine statutory duplicate article keys enacted across separate tax reforms: **`485-1`**, **`512-22`**, and **`623-2`**.
- **Unresolved Citations (`63` hits in [faults/unresolved.csv](faults/unresolved.csv))**:
  - Includes source-hyperlinking defects in Secretaría del Senado where `Código de Procedimiento Penal` (Ley 906/2004) Art. 314 links `"C.P."` to `constitucion_politica_1991.html#397` / `#404` / `#104-a` (which belong to the *Código Penal*, as the Constitution has only 380 permanent articles).

> **Note on verification layers:** Level-1 flags in `faults/*.csv` distinguish kernel-certified structural mismatches in the compiled dataset from human legal classification (e.g., whether a flag is an enacted legislative defect vs. a Secretaría del Senado transcription/linking artifact). Always consult the official *Diario Oficial* and *Corte Constitucional* rulings.
