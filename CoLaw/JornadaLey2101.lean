/-!
# CoLaw.JornadaLey2101 — Gradual Reduction of Colombia's Workweek (Ley 2101 de 2021 & CST Art. 161)

Formalizes **Ley 2101 de 2021** (Arts. 2, 3, 4, 6) and **Código Sustantivo del Trabajo Art. 161**
(as further amended by **Ley 2466 de 2025 Art. 11**):
- Gradual weekly maximum workweek transition (each step effective July 15):
  - `≤ 2022`: 48 hours/week
  - `2023`: 47 hours/week (`-1h`)
  - `2024`: 46 hours/week (`-1h`)
  - `2025`: 44 hours/week (`-2h`)
  - `≥ 2026`: 42 hours/week (`-2h`, final equilibrium)
- **Art. 4 (Wage Preservation)**: Reducing weekly hours cannot reduce monthly salary or benefits;
  consequently, the implicit hourly rate rises by an exact factor of `8/7` (`+14.2857%`).
- **Art. 6 (Large-Employer Exoneration Cliff)**: Once weekly hours reach 42h, employers with
  `> 50` workers are exonerated from **Ley 50 de 1990 Art. 21** (2h/week of mandatory recreational/
  cultural/training activities). As a result, net productive hours for a large employer drop
  from `46 → 45 → 44 → 42` in 2022–2025, and then experience **zero net reduction** (`42 → 42`)
  in the final 2025 → 2026 step!
-/

namespace CoLaw.JornadaLey2101

/-- Statutory maximum ordinary weekly hours after July 15 of calendar year `y`
    (Ley 2101 de 2021 Art. 3; CST Art. 161). -/
def maxWeeklyHours (year : Nat) : Nat :=
  if year ≤ 2022 then 48
  else if year = 2023 then 47
  else if year = 2024 then 46
  else if year = 2025 then 44
  else 42

/-- Whether Ley 2101 Art. 6 exonerates employers (>50 workers) from Ley 50/1990 Art. 21
    (2 weekly hours of recreational/cultural/training activities). Exoneration triggers
    exclusively once the 42-hour weekly workweek is implemented. -/
def exoneratedLey50Art21 (weeklyHours : Nat) : Bool :=
  weeklyHours ≤ 42

/-- Net weekly productive hours for an employer with >50 employees under Ley 50/1990 Art. 21
    combined with Ley 2101/2021 Art. 6. -/
def netProductiveHoursLargeEmployer (year : Nat) : Nat :=
  let h := maxWeeklyHours year
  if exoneratedLey50Art21 h then h else h - 2

/-- Daily maximum under CST Art. 161 flexible schedule (`jornada flexible`):
    between 4 and 9 continuous hours/day across 5 to 6 days/week. -/
def validFlexibleSchedule (daysPerWeek dailyMin dailyMax totalHours : Nat) : Prop :=
  5 ≤ daysPerWeek ∧ daysPerWeek ≤ 6 ∧
  4 ≤ dailyMin ∧ dailyMin ≤ dailyMax ∧ dailyMax ≤ 9 ∧
  daysPerWeek * dailyMin ≤ totalHours ∧ totalHours ≤ daysPerWeek * dailyMax

/-- 1. Statutory weekly cap is monotonically non-increasing across all years. -/
theorem weekly_hours_monotone (y₁ y₂ : Nat) (hle : y₁ ≤ y₂) :
    maxWeeklyHours y₂ ≤ maxWeeklyHours y₁ := by
  unfold maxWeeklyHours
  repeat (first | split | omega)

/-- 2. Exact convergence to 42 hours/week for every year from 2026 onward. -/
theorem transition_convergence_2026 (y : Nat) (hy : y ≥ 2026) :
    maxWeeklyHours y = 42 := by
  unfold maxWeeklyHours
  repeat (first | split | omega)

/-- 3. Total statutory reduction from 2022 to 2026 is exactly 6 hours/week (12.5%). -/
theorem total_reduction_six_hours :
    maxWeeklyHours 2022 - maxWeeklyHours 2026 = 6 ∧
    maxWeeklyHours 2022 * 7 = maxWeeklyHours 2026 * 8 := by
  decide +kernel

/-- 4. Exact hourly wage appreciation ratio (Ley 2101 Art. 4):
    Under constant monthly salary `S > 0`, the ratio of implicit hourly wage at 42h vs 48h
    satisfies exact cross-multiplication `48 * S * 7 = 42 * S * 8` (a `+1/7 ≈ +14.29%` raise
    per hour worked) and strictly increases hourly compensation. -/
theorem wage_preservation_hourly_appreciation (salary : Nat) (hs : salary > 0) :
    salary * maxWeeklyHours 2022 > salary * maxWeeklyHours 2026 ∧
    (salary * maxWeeklyHours 2022) * 7 = (salary * maxWeeklyHours 2026) * 8 := by
  have h22 : maxWeeklyHours 2022 = 48 := rfl
  have h26 : maxWeeklyHours 2026 = 42 := rfl
  rw [h22, h26]
  omega

/-- 5. **Ley 2101 Art. 6 Large-Employer Zero-Reduction Paradox (2025 → 2026)**:
    In 2025 (44h/week), large employers (>50 workers) still owe 2h/week under Ley 50/1990 Art. 21,
    leaving `44 - 2 = 42` productive hours. In 2026 (42h/week), Art. 6 extinguishes the 2h obligation,
    leaving `42 - 0 = 42` productive hours — **zero net drop in productive hours** in the final year! -/
theorem ley2101_art6_large_employer_plateau :
    netProductiveHoursLargeEmployer 2022 = 46 ∧
    netProductiveHoursLargeEmployer 2023 = 45 ∧
    netProductiveHoursLargeEmployer 2024 = 44 ∧
    netProductiveHoursLargeEmployer 2025 = 42 ∧
    netProductiveHoursLargeEmployer 2026 = 42 ∧
    netProductiveHoursLargeEmployer 2025 = netProductiveHoursLargeEmployer 2026 := by
  decide +kernel

/-- 6. **Early-Adoption Advantage for Large Employers**:
    A large employer adopting 42h voluntarily in 2025 gets the exact same 42 net productive hours
    as waiting at 44h, while saving 2 hours/week of recreational overhead and Day of the Family. -/
theorem early_adoption_dominates_2025 :
    netProductiveHoursLargeEmployer 2026 = netProductiveHoursLargeEmployer 2025 ∧
    maxWeeklyHours 2026 < maxWeeklyHours 2025 := by
  decide +kernel

/-- 7. **CST Art. 161 Flexible Schedule Feasibility at 42h**:
    A 42-hour week is feasible on BOTH a 5-day schedule (e.g., 4 days × 8h + 1 day × 10h fails max 9h,
    but 3 days × 8h + 2 days × 9h = 42h satisfies `[4, 9]`) AND a 6-day schedule (6 × 7h = 42h). -/
theorem flexible_42h_feasible_5_and_6_days :
    validFlexibleSchedule 5 8 9 42 ∧ validFlexibleSchedule 6 7 7 42 := by
  unfold validFlexibleSchedule
  omega

/-- 8. **5-Day Uniform 8h Cap Infeasibility**:
    Under CST Art. 161's ordinary 8h/day cap without flexible 9h days, 5 days yields at most 40h < 42h;
    reaching 42h on a 5-day week strictly requires at least one day > 8 hours. -/
theorem five_days_at_8h_cannot_reach_42h :
    ¬ validFlexibleSchedule 5 4 8 42 := by
  unfold validFlexibleSchedule
  omega

end CoLaw.JornadaLey2101
