import CoLaw.JornadaLey2101

/-!
# CoLaw.ReformaLaboral2466 — Ley 2466 de 2025 (Night Shift CST Art. 160 & Sunday Surcharge Art. 179)

Formalizes the core wage-surcharge reforms enacted by **Ley 2466 de 2025**:

1. **Art. 10 (amending CST Art. 160 — *Trabajo Diurno y Nocturno*)**:
   - Pre-2025 (Ley 1846/2017): Daytime `06:00–21:00` (`15h`), Nighttime `21:00–06:00` (`9h`).
   - Ley 2466/2025: Daytime `06:00–19:00` (`13h`), Nighttime `19:00–06:00` (`11h`).
   - Proves exact `24`-hour partition (`13 + 11 = 24`) and exact `+2` extra night-surcharge hours
     (`+35%` surcharge under CST Art. 168) for any shift spanning `[19:00, 21:00)`.
2. **Art. 14 (amending CST Art. 179 — *Recargo Dominical y Festivo*)**:
   - Pre-Jul 2025: `75%` surcharge (`175%` total pay)
   - Jul 1, 2025: `80%` surcharge (`180%` total pay)
   - Jul 1, 2026: `90%` surcharge (`190%` total pay)
   - Jul 1, 2027+: `100%` surcharge (`200%` total pay)
3. **Compounded Ley 2101 + Ley 2466 Hourly Sunday Cost Theorem**:
   Combining the weekly workweek reduction (`48h → 42h`, exact multiplier `8/7`) with the Sunday
   pay increase (`175% → 200%`, exact multiplier `8/7`) raises the employer's hourly Sunday cost
   by an **exact rational square `(8/7)² = 64/49 ≈ +30.612%`**!
-/

namespace CoLaw.ReformaLaboral2466

/-! ## Part 1: CST Art. 160 Night Shift Window (Ley 2466/2025 Art. 10) -/

/-- Whether hour `h ∈ [0, 23]` is nighttime under pre-2025 law (21:00–06:00). -/
def isNightPre2025 (h : Nat) : Bool :=
  h < 6 || h ≥ 21

/-- Whether hour `h ∈ [0, 23]` is nighttime under Ley 2466/2025 Art. 10 (19:00–06:00). -/
def isNightLey2466 (h : Nat) : Bool :=
  h < 6 || h ≥ 19

/-- Count nighttime hours in a 24-hour day `[0, 23]`. -/
def countHours (p : Nat → Bool) : Nat :=
  (List.range 24).countP p

/-- 1. **Exact 24-Hour Partition & +2h Night Expansion (CST Art. 160)**:
    Pre-2025 had `15h` day / `9h` night; Ley 2466/2025 has `13h` day / `11h` night (`+2h` night). -/
theorem art160_night_window_expansion :
    countHours isNightPre2025 = 9 ∧
    countHours isNightLey2466 = 11 ∧
    countHours (fun h => !isNightLey2466 h) = 13 ∧
    countHours isNightLey2466 + countHours (fun h => !isNightLey2466 h) = 24 ∧
    countHours isNightLey2466 - countHours isNightPre2025 = 2 := by
  decide +kernel

/-- 2. **Exact Reclassified Band (`19:00` and `20:00`)**:
    An hour `h < 24` flips from daytime to nighttime under Ley 2466 iff `h = 19 ∨ h = 20`. -/
theorem art160_reclassified_hours (h : Nat) (hh : h < 24) :
    (!isNightPre2025 h && isNightLey2466 h) = true ↔ (h = 19 ∨ h = 20) := by
  unfold isNightPre2025 isNightLey2466
  simp only [Bool.and_eq_true, Bool.not_eq_true', Bool.or_eq_true, Bool.or_eq_false_iff,
    decide_eq_true_eq, decide_eq_false_iff_not]
  omega

/-- 3. **Evening Shift (`14:00–22:00`) Night Surcharge Tripling**:
    On a standard 8-hour afternoon/evening shift (`14:00` to `22:00`), night-surcharge hours
    triple from `1` hour (`21:00–22:00`) to `3` hours (`19:00–22:00`), raising total night
    surcharge (`35%` per hour) from `35%` to `105%` of one hourly wage! -/
theorem evening_shift_night_hours_triple :
    let shift := [14, 15, 16, 17, 18, 19, 20, 21]
    shift.countP isNightPre2025 = 1 ∧
    shift.countP isNightLey2466 = 3 ∧
    shift.countP isNightLey2466 * 35 = 105 := by
  decide +kernel

/-! ## Part 2: CST Art. 179 Sunday & Holiday Surcharge Gradual Transition (Ley 2466/2025 Art. 14) -/

/-- Statutory Sunday/holiday surcharge percentage (effective July 1 of each year). -/
def sundaySurchargePct (year : Nat) : Nat :=
  if year ≤ 2024 then 75
  else if year = 2025 then 80
  else if year = 2026 then 90
  else 100

/-- Total Sunday hourly pay multiplier in percent (`100 + surchargePct`). -/
def sundayTotalPayPct (year : Nat) : Nat :=
  100 + sundaySurchargePct year

/-- 4. **Sunday Surcharge Monotonicity & 2027 Convergence to 100%**. -/
theorem sunday_surcharge_monotone (y₁ y₂ : Nat) (hle : y₁ ≤ y₂) :
    sundaySurchargePct y₁ ≤ sundaySurchargePct y₂ := by
  unfold sundaySurchargePct
  repeat (first | split | omega)

theorem sunday_surcharge_convergence_2027 (y : Nat) (hy : y ≥ 2027) :
    sundaySurchargePct y = 100 := by
  unfold sundaySurchargePct
  repeat (first | split | omega)

/-- 5. **Compounded Ley 2101 + Ley 2466 Hourly Sunday Cost Theorem (`64/49 ≈ +30.61%`)**:
    Under constant monthly salary `S > 0`:
    - 2022 hourly Sunday cost is proportional to `175 / 48`.
    - 2027 hourly Sunday cost is proportional to `200 / 42`.
    Cross-multiplying proves the exact rational ratio `(200 / 42) / (175 / 48) = 64 / 49`! -/
theorem compounded_ley2101_ley2466_sunday_cost (salary : Nat) (hs : salary > 0) :
    let h22 := CoLaw.JornadaLey2101.maxWeeklyHours 2022
    let h27 := CoLaw.JornadaLey2101.maxWeeklyHours 2027
    let p22 := sundayTotalPayPct 2022
    let p27 := sundayTotalPayPct 2027
    (salary * p27 * h22) * 49 = (salary * p22 * h27) * 64 ∧
    salary * p27 * h22 > salary * p22 * h27 := by
  have hh22 : CoLaw.JornadaLey2101.maxWeeklyHours 2022 = 48 := rfl
  have hh27 : CoLaw.JornadaLey2101.maxWeeklyHours 2027 = 42 := rfl
  have hp22 : sundayTotalPayPct 2022 = 175 := rfl
  have hp27 : sundayTotalPayPct 2027 = 200 := rfl
  dsimp only
  rw [hh22, hh27, hp22, hp27]
  omega

/-- 6. **Compounded Sunday-Night Shift Cost (`+35%` Night + `100%` Sunday = `235%` vs `210%` in 2022)**:
    Combining `235%` total pay at `42h` (2027) vs `210%` total pay at `48h` (2022) gives
    exact ratio `(235 * 48) / (210 * 42) = 188 / 147 ≈ +27.89%`. -/
theorem compounded_sunday_night_cost (salary : Nat) :
    (salary * (sundayTotalPayPct 2027 + 35) * CoLaw.JornadaLey2101.maxWeeklyHours 2022) * 147 =
    (salary * (sundayTotalPayPct 2022 + 35) * CoLaw.JornadaLey2101.maxWeeklyHours 2027) * 188 := by
  have hh22 : CoLaw.JornadaLey2101.maxWeeklyHours 2022 = 48 := rfl
  have hh27 : CoLaw.JornadaLey2101.maxWeeklyHours 2027 = 42 := rfl
  have hp22 : sundayTotalPayPct 2022 = 175 := rfl
  have hp27 : sundayTotalPayPct 2027 = 200 := rfl
  rw [hh22, hh27, hp22, hp27]
  omega

end CoLaw.ReformaLaboral2466
