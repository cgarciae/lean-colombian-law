/-!
# CoLaw.EstatutoTributario — ET Art. 241 UVT Marginal Brackets, Micro-Cliff & Art. 336 Cap

Formalizes Colombia's personal income tax schedule in **Estatuto Tributario Art. 241**
(as amended by **Ley 2010 de 2019 Art. 34**) and the **Art. 336** exempt-income & deduction
limit (as amended by **Ley 2277 de 2022 Art. 7**).

All arithmetic uses exact integer scaling in **centésimas de UVT (`c = 100 × UVT`)** and
scaled tax (`10000 × UVT`, i.e., `100 × c`) so there is **zero floating-point or division rounding**:

| Bracket | Taxable Income (`UVT`) | Marginal Rate | Statutory Offset (`UVT`) | Exact Continuity Offset | Discrepancy |
| --- | --- | --- | --- | --- | --- |
| 1 | `[0, 1090]` | 0% | 0 | 0 | 0 |
| 2 | `(1090, 1700]` | 19% | 0 | 0 | 0 |
| 3 | `(1700, 4100]` | 28% | **116** | **115.90** | **`+0.10 UVT` micro-cliff!** |
| 4 | `(4100, 8670]` | 33% | 788 | 788.00 | 0 |
| 5 | `(8670, 18970]` | 35% | 2296 | 2296.10 | `-0.10 UVT` taxpayer bonus |
| 6 | `(18970, 31000]` | 37% | 5901 | 5901.00 | 0 |
| 7 | `> 31000` | 39% | 10352 | 10352.10 | `-0.10 UVT` taxpayer bonus |

**Headline Findings (Machine-Checked)**:
1. **ET Art. 241 `1,700 UVT` Micro-Cliff (*Error de Salto*)**: Because Congress rounded
   `19% × (1700 - 1090) = 115.90 UVT` up to `116 UVT`, increasing taxable income by `+0.01 UVT`
   from `1,700.00` to `1,700.01 UVT` increases tax by `+0.1028 UVT` — a **`1,028%` effective marginal
   rate** that strictly drops after-tax net income by `-0.0928 UVT`!
2. **Dead Zone at `1,700 UVT`**: Every taxable income in `[1700.01, 1700.13] UVT` yields strictly
   LESS after-tax net income than `1,700.00 UVT`.
3. **Taxpayer-Favorable Discontinuities**: At `8,670 UVT` and `31,000 UVT`, rounding down by
   `0.10 UVT` makes tax *strictly decrease* on a `+0.01 UVT` raise!
4. **ET Art. 336 (Ley 2277/2022) Deduction Cap Crossover**: The dual ceiling `min(40% × netIncome, 1340 UVT)`
   switches from percentage-bound to absolute-cap-bound at **exact crossover `3,350 UVT`**.
-/

namespace CoLaw.EstatutoTributario

/-- Exact tax in units of `10⁻⁴ UVT` (`10000 = 1.0000 UVT`) given taxable income `c` in `10⁻² UVT`
    (`100 = 1.00 UVT`), following literal Estatuto Tributario Art. 241 (Ley 2010/2019 Art. 34). -/
def taxArt241Scaled (c : Nat) : Nat :=
  if c ≤ 109000 then 0
  else if c ≤ 170000 then 19 * (c - 109000)
  else if c ≤ 410000 then 28 * (c - 170000) + 1160000
  else if c ≤ 867000 then 33 * (c - 410000) + 7880000
  else if c ≤ 1897000 then 35 * (c - 867000) + 22960000
  else if c ≤ 3100000 then 37 * (c - 1897000) + 59010000
  else 39 * (c - 3100000) + 103520000

/-- Exact after-tax net income in units of `10⁻⁴ UVT` (`100 * c - taxArt241Scaled c`). -/
def netArt241Scaled (c : Nat) : Nat :=
  100 * c - taxArt241Scaled c

/-- 1. Tax never exceeds 39% of total taxable income (hence never exceeds 100%). -/
theorem tax_always_below_income (c : Nat) :
    taxArt241Scaled c ≤ 39 * c := by
  unfold taxArt241Scaled
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

/-- 2. **ET Art. 241 `1,700 UVT` Rounding Micro-Cliff (*Error de Salto*)**:
    At `1,700.00 UVT` (`c = 170000`), tax is `115.9000 UVT` (`1159000`).
    At `1,700.01 UVT` (`c = 170001`), tax jumps to `116.0028 UVT` (`1160028`).
    A `+0.01 UVT` raise triggers a `+0.1028 UVT` tax spike and drops net income by `-0.0928 UVT`! -/
theorem art241_1700_uvt_micro_cliff :
    taxArt241Scaled 170000 = 1159000 ∧
    taxArt241Scaled 170001 = 1160028 ∧
    netArt241Scaled 170001 < netArt241Scaled 170000 ∧
    netArt241Scaled 170000 - netArt241Scaled 170001 = 928 := by
  decide +kernel

/-- 3. **Exact Dead Zone Above `1,700 UVT`**:
    Every income in `[1700.01, 1700.13] UVT` yields strictly lower after-tax net income than `1,700.00 UVT`.
    Recovery occurs at `1,700.14 UVT` (`c = 170014`). -/
theorem art241_1700_uvt_dead_zone (c : Nat) (hlo : 170001 ≤ c) (hhi : c ≤ 170013) :
    netArt241Scaled c < netArt241Scaled 170000 := by
  have hbase : netArt241Scaled 170000 = 15841000 := rfl
  rw [hbase]
  unfold netArt241Scaled taxArt241Scaled
  repeat (first | split | omega)

/-- 4. **Non-Monotonicity of Tax at `8,670 UVT` and `31,000 UVT`** (taxpayer-favorable rounding):
    Because Congress rounded `2296.10 → 2296` and `10352.10 → 10352`, earning `+0.01 UVT`
    strictly *decreases* total tax owed at both `8,670 UVT` and `31,000 UVT`! -/
theorem art241_taxpayer_favorable_dips :
    taxArt241Scaled 867000 = 22961000 ∧
    taxArt241Scaled 867001 = 22960035 ∧
    taxArt241Scaled 867001 < taxArt241Scaled 867000 ∧
    taxArt241Scaled 3100000 = 103521000 ∧
    taxArt241Scaled 3100001 = 103520039 ∧
    taxArt241Scaled 3100001 < taxArt241Scaled 3100000 := by
  decide +kernel

/-- 5. **Continuity at Exact Boundaries `1,090`, `4,100`, and `18,970 UVT`**:
    At the three exact boundaries, statutory offsets match the prior bracket limit with zero jump. -/
theorem art241_exact_boundaries :
    taxArt241Scaled 109000 = 0 ∧
    taxArt241Scaled 410000 = 7880000 ∧
    taxArt241Scaled 1897000 = 59010000 := by
  decide +kernel

/-! ## ET Art. 336 (Ley 2277 de 2022 Art. 7) — 40% vs. 1,340 UVT Cap Crossover -/

/-- Maximum combined exempt income + deductions in `10⁻² UVT` (`min(40% × netIncome, 1340 UVT)`).
    Scaled by 100 to avoid division: `min(40 * incomeUvt, 134000)`. -/
def art336CapScaled100 (incomeUvt : Nat) : Nat :=
  min (40 * incomeUvt) 134000

/-- 6. **ET Art. 336 Exact Crossover at `3,350 UVT`**:
    The 1,340 UVT absolute ceiling enacted by Ley 2277 de 2022 strictly binds iff
    net cedular income exceeds `3,350 UVT` (down from the pre-2022 `5,040 UVT` cap,
    which previously bound only above `12,600 UVT` — a `73.4%` reduction in the crossover threshold). -/
theorem art336_cap_crossover_3350 (incomeUvt : Nat) :
    art336CapScaled100 incomeUvt = 134000 ↔ incomeUvt ≥ 3350 := by
  unfold art336CapScaled100
  omega

/-- Pre-Ley 2277 (5,040 UVT cap) vs Post-Ley 2277 (1,340 UVT cap) exact crossover comparison. -/
theorem art336_ley2277_cap_reduction :
    40 * 3350 = 134000 ∧
    40 * 12600 = 504000 ∧
    5040 - 1340 = 3700 := by
  decide +kernel

end CoLaw.EstatutoTributario
