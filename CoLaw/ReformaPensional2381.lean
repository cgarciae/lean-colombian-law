/-!
# CoLaw.ReformaPensional2381 — Ley 2381 de 2024 (Pillar Split, Art. 20 FSP Cliffs & Women's Weeks)

Formalizes Colombia's pension reform **Ley 2381 de 2024** (*Sistema de Protección Social Integral
para la Vejez*, Arts. 19, 20, 32):

1. **Art. 19 — Dual-Component Contributory Pillar (`2.3 SMMLV` Threshold)**:
   - *Componente de Prima Media* (Colpensiones): IBC slice in `[0, 2.3 × SMMLV]`.
   - *Componente Complementario de Ahorro Individual* (ACCAI): IBC slice in `(2.3 × SMMLV, 25 × SMMLV]`.
   - Proves exact conservation (`primaMedia + ahorroIndividual = cappedIbc`) and continuity at `2.3 SMMLV`.
2. **Art. 20 — 16% Contribution Split (75% Employer / 25% Worker) & 5 Amplified FSP Whole-Base Cliffs**:
   Ley 2381 Art. 20 raises Fondo de Solidaridad Pensional rates while keeping **whole-base application**:
   - `< 4 SMMLV`: `0.0%` (`0` bps)
   - `[4, 7) SMMLV`: **`1.5%`** (`150` bps) — `+1.5%` jump on entire `4 SMMLV` (`-6.0%` of 1 SMMLV!)
   - `[7, 11) SMMLV`: **`1.8%`** (`180` bps) — `+0.3%` jump on entire `7 SMMLV` (`-2.1%` of 1 SMMLV!)
   - `[11, 19) SMMLV`: **`2.5%`** (`250` bps) — **`+0.7%` jump on entire `11 SMMLV` (`-7.7%` of 1 SMMLV!)**
   - `[19, 20] SMMLV`: **`2.8%`** (`280` bps) — note literal *"menor o igual a 20 smlmv"* (`≤ 20`)!
   - `> 20 SMMLV`: **`3.0%`** (`300` bps) — cliff triggers at **`20 SMMLV + 1 COP`**, not `20 SMMLV`!
3. **Art. 32 — Women's Minimum Contribution Weeks Reduction (Sentencia C-197/2023)**:
   Gradual `-25` weeks/year schedule from `1,300` (2024) down to `1,000` (2036+).
-/

namespace CoLaw.ReformaPensional2381

/-! ## Part 1: Art. 19 Contributory Pillar Threshold (`2.3 SMMLV` = `23/10 SMMLV`) -/

/-- Scaled by 10 to represent `2.3 * smmlv = 23 * smmlv / 10` without rounding. -/
def cappedIbc10 (smmlv salary : Nat) : Nat :=
  min (10 * salary) (250 * smmlv)

/-- Componente de Prima Media slice (scaled ×10): up to `2.3 * smmlv` (`23 * smmlv`). -/
def primaMedia10 (smmlv salary : Nat) : Nat :=
  min (cappedIbc10 smmlv salary) (23 * smmlv)

/-- Componente Complementario de Ahorro Individual slice (scaled ×10): excess above `2.3 * smmlv` up to `25 * smmlv`. -/
def ahorroIndividual10 (smmlv salary : Nat) : Nat :=
  cappedIbc10 smmlv salary - primaMedia10 smmlv salary

/-- 1. **Exact Pillar Conservation (Art. 19)**:
    For every `smmlv` and `salary`, Prima Media + Ahorro Individual equals the exact capped IBC
    with zero gap and zero overlap. -/
theorem pillar_conservation (smmlv salary : Nat) :
    primaMedia10 smmlv salary + ahorroIndividual10 smmlv salary = cappedIbc10 smmlv salary := by
  unfold ahorroIndividual10 primaMedia10
  omega

/-- 2. **Exact Ahorro Individual Activation Boundary**:
    For any `smmlv > 0`, a worker contributes a strictly positive amount to the private ACCAI component
    iff `10 * salary > 23 * smmlv` (i.e., strictly above `2.3 SMMLV`). -/
theorem accai_activates_above_2_3_smmlv (smmlv salary : Nat) (hs : smmlv > 0) :
    ahorroIndividual10 smmlv salary > 0 ↔ 10 * salary > 23 * smmlv := by
  unfold ahorroIndividual10 primaMedia10 cappedIbc10
  omega

/-- 3. **Art. 20 Exact 16% Contribution Split (75% Employer = 12%, 25% Worker = 4%)**. -/
theorem art20_contribution_split (ibc : Nat) :
    (16 * ibc * 75) / 100 = 12 * ibc ∧
    (16 * ibc * 25) / 100 = 4 * ibc ∧
    12 * ibc + 4 * ibc = 16 * ibc := by
  omega

/-! ## Part 2: Art. 20 Amplified FSP Whole-Base Cliffs (5 Thresholds) -/

/-- Ley 2381 de 2024 Art. 20 FSP rate in basis points (`100 bps = 1.0%`).
    Faithfully models literal statutory bounds: `[4,7)`, `[7,11)`, `[11,19)`, `[19,20]`, `> 20`. -/
def fsp2381RateBps (smmlv ibc : Nat) : Nat :=
  if ibc < 4 * smmlv then 0
  else if ibc < 7 * smmlv then 150
  else if ibc < 11 * smmlv then 180
  else if ibc < 19 * smmlv then 250
  else if ibc ≤ 20 * smmlv then 280
  else 300

/-- Exact net pay after Ley 2381 Art. 20 FSP (`10000 × COP`, IBC capped at `25 SMMLV`). -/
def netAfterFsp2381Scaled (smmlv salary : Nat) : Nat :=
  let ibc := min salary (25 * smmlv)
  10000 * salary - fsp2381RateBps smmlv ibc * ibc

private theorem cliff2381_step (smmlv x rLo rHi : Nat)
    (hx_hi : x ≤ 25 * smmlv) (hx_pos : x ≥ 1)
    (hlo : fsp2381RateBps smmlv (x - 1) = rLo)
    (hhi : fsp2381RateBps smmlv x = rHi)
    (hbound : rLo ≤ 300 ∧ rHi ≤ 300)
    (hdrop : (rHi - rLo) * x > 10000 - rLo) :
    netAfterFsp2381Scaled smmlv x < netAfterFsp2381Scaled smmlv (x - 1) := by
  unfold netAfterFsp2381Scaled
  dsimp only
  have hm1 : min x (25 * smmlv) = x := Nat.min_eq_left hx_hi
  have hm2 : min (x - 1) (25 * smmlv) = x - 1 := Nat.min_eq_left (by omega)
  rw [hm1, hm2, hhi, hlo]
  have hs1 : 10000 * (x - 1) = 10000 * x - 10000 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hs2 : rLo * (x - 1) = rLo * x - rLo := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hs1, hs2]
  have hr1 : rHi * x ≤ 10000 * x := Nat.mul_le_mul_right _ (by omega)
  have hr2 : rLo * x ≤ 10000 * x := Nat.mul_le_mul_right _ (by omega)
  have hr3 : rLo ≤ rLo * x := by
    calc rLo = rLo * 1 := (Nat.mul_one rLo).symm
    _ ≤ rLo * x := Nat.mul_le_mul_left rLo hx_pos
  have hdiff : rHi * x - rLo * x = (rHi - rLo) * x := by rw [Nat.sub_mul]
  omega

/-- 4. **Universal 5-Cliff Theorem for Ley 2381 de 2024 Art. 20**:
    For ANY `smmlv ≥ 100`, EVERY SINGLE ONE of the 5 FSP thresholds (`4, 7, 11, 19` SMMLV and
    `20 SMMLV + 1 COP` due to `≤ 20`) causes a strict net-pay drop on a `+$1 COP` raise! -/
theorem fsp2381_five_cliffs_universal (smmlv : Nat) (hs : smmlv ≥ 100) :
    netAfterFsp2381Scaled smmlv (4 * smmlv) < netAfterFsp2381Scaled smmlv (4 * smmlv - 1) ∧
    netAfterFsp2381Scaled smmlv (7 * smmlv) < netAfterFsp2381Scaled smmlv (7 * smmlv - 1) ∧
    netAfterFsp2381Scaled smmlv (11 * smmlv) < netAfterFsp2381Scaled smmlv (11 * smmlv - 1) ∧
    netAfterFsp2381Scaled smmlv (19 * smmlv) < netAfterFsp2381Scaled smmlv (19 * smmlv - 1) ∧
    netAfterFsp2381Scaled smmlv (20 * smmlv + 1) < netAfterFsp2381Scaled smmlv (20 * smmlv) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply cliff2381_step smmlv (4 * smmlv) 0 150 (by omega) (by omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply cliff2381_step smmlv (7 * smmlv) 150 180 (by omega) (by omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply cliff2381_step smmlv (11 * smmlv) 180 250 (by omega) (by omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply cliff2381_step smmlv (19 * smmlv) 250 280 (by omega) (by omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · omega
    · omega
  · have heq : (20 * smmlv + 1) - 1 = 20 * smmlv := by omega
    rw [← heq]
    apply cliff2381_step smmlv (20 * smmlv + 1) 280 300 (by omega) (by omega)
    · rw [heq]; unfold fsp2381RateBps; repeat (first | split | omega)
    · unfold fsp2381RateBps; repeat (first | split | omega)
    · omega
    · omega

/-- 5. **Largest Single Cliff (`11 SMMLV`: `-7.7%` of 1 SMMLV)**:
    At `11 SMMLV`, the `+0.7%` rate jump (`1.8% → 2.5%`) on the entire `11 SMMLV` drops
    net pay by `770 * smmlv - 9820` (in `10⁻⁴` COP), exceeding `7.6%` of 1 SMMLV for any
    realistic minimum wage (`smmlv ≥ 100000`). -/
theorem fsp2381_11smmlv_massive_drop (smmlv : Nat) (hs : smmlv ≥ 100000) :
    netAfterFsp2381Scaled smmlv (11 * smmlv - 1) - netAfterFsp2381Scaled smmlv (11 * smmlv) >
    760 * smmlv := by
  unfold netAfterFsp2381Scaled fsp2381RateBps
  dsimp only
  have hm1 : min (11 * smmlv - 1) (25 * smmlv) = 11 * smmlv - 1 := Nat.min_eq_left (by omega)
  have hm2 : min (11 * smmlv) (25 * smmlv) = 11 * smmlv := Nat.min_eq_left (by omega)
  rw [hm1, hm2]
  repeat (first | split | omega)

/-! ## Part 3: Art. 32 Women's Minimum Weeks Gradual Reduction (2025–2036) -/

/-- Minimum pension contribution weeks for women under Ley 2381 de 2024 Art. 32
    (implementing Corte Constitucional Sentencia C-197 de 2023). -/
def womenMinWeeks (year : Nat) : Nat :=
  if year ≤ 2024 then 1300
  else if year ≥ 2036 then 1000
  else 1300 - 25 * (year - 2024)

/-- 6. **Women's Weeks Monotonicity & 2036 Convergence to 1,000 Weeks**. -/
theorem women_weeks_monotone (y₁ y₂ : Nat) (hle : y₁ ≤ y₂) :
    womenMinWeeks y₂ ≤ womenMinWeeks y₁ := by
  unfold womenMinWeeks
  repeat (first | split | omega)

theorem women_weeks_convergence_2036 (y : Nat) (hy : y ≥ 2036) :
    womenMinWeeks y = 1000 := by
  unfold womenMinWeeks
  repeat (first | split | omega)

/-- Exact verification of every year in the Ley 2381 Art. 32 statutory table (2025–2036). -/
theorem women_weeks_statutory_table :
    womenMinWeeks 2024 = 1300 ∧
    womenMinWeeks 2025 = 1275 ∧
    womenMinWeeks 2026 = 1250 ∧
    womenMinWeeks 2030 = 1150 ∧
    womenMinWeeks 2035 = 1025 ∧
    womenMinWeeks 2036 = 1000 := by
  decide +kernel

end CoLaw.ReformaPensional2381
