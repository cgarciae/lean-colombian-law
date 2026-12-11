/-!
# CoLaw.SeguridadSocial — Fondo de Solidaridad Pensional (6 Whole-Base Cliffs) & Salario Integral

Formalizes **Ley 100 de 1993 Art. 27** (as amended by **Ley 797 de 2003 Art. 8**), **Ley 797 de 2003
Art. 5** (25 SMMLV IBC ceiling), and **CST Art. 132** (*Salario Integral*):

The **Fondo de Solidaridad Pensional (FSP)** applies a flat percentage to the **entire IBC**
(*Ingreso Base de Cotización*), NOT marginally:
- `< 4 SMMLV`: `0.0%` (`0` bps)
- `[4, 16) SMMLV`: `1.0%` (`100` bps)
- `[16, 17) SMMLV`: `1.2%` (`120` bps)
- `[17, 18) SMMLV`: `1.4%` (`140` bps)
- `[18, 19) SMMLV`: `1.6%` (`160` bps)
- `[19, 20) SMMLV`: `1.8%` (`180` bps)
- `≥ 20 SMMLV`: `2.0%` (`200` bps)

**Headline Results (Proven Universally in Core Lean 4)**:
1. Every single one of the **6 statutory thresholds** (`4, 16, 17, 18, 19, 20 SMMLV`) produces a
   strict **net-pay drop (*error de salto*)** on a `+$1 COP` raise!
2. Crossing `4 SMMLV` triggers an immediate jump of `1.0%` on the entire salary (`4%` of 1 SMMLV),
   creating a provable dead zone where earning more yields strictly less take-home pay.
3. For *Salario Integral* (CST Art. 132: `≥ 13 SMMLV`, IBC = `70%` of salary capped at `25 SMMLV`),
   the `25 SMMLV` ceiling binds precisely when `7 * salary > 250 * smmlv` (`≈ 35.71 SMMLV`).
-/

namespace CoLaw.SeguridadSocial

/-- FSP contribution rate in basis points (100 bps = 1.0%, 10000 bps = 100%) per Ley 797/2003 Art. 8. -/
def fspRateBps (smmlv ibc : Nat) : Nat :=
  if ibc < 4 * smmlv then 0
  else if ibc < 16 * smmlv then 100
  else if ibc < 17 * smmlv then 120
  else if ibc < 18 * smmlv then 140
  else if ibc < 19 * smmlv then 160
  else if ibc < 20 * smmlv then 180
  else 200

/-- Exact IBC after applying Ley 797/2003 Art. 5 ceiling of `25 * smmlv`. -/
def cappedIbc (smmlv rawIbc : Nat) : Nat :=
  min rawIbc (25 * smmlv)

/-- Exact scaled net pay after FSP (`10000 × COP`, zero rounding error):
    `10000 * salary - fspRateBps smmlv (cappedIbc smmlv salary) * cappedIbc smmlv salary`. -/
def netAfterFspScaled (smmlv salary : Nat) : Nat :=
  let ibc := cappedIbc smmlv salary
  10000 * salary - fspRateBps smmlv ibc * ibc

/-- Helper: at any threshold `k * smmlv` (`k ≤ 25`), crossing from `k * smmlv - 1` to `k * smmlv`
    where rate jumps by at least `Δ ≥ 20` bps drops net pay whenever `k * Δ * smmlv > 10000`. -/
private theorem whole_base_cliff_lemma (smmlv k rLo rHi : Nat)
    (hk : k ≤ 25) (hpos : k * smmlv ≥ 1)
    (hlo : fspRateBps smmlv (k * smmlv - 1) = rLo)
    (hhi : fspRateBps smmlv (k * smmlv) = rHi)
    (hbound : rLo ≤ 200 ∧ rHi ≤ 200)
    (hdrop : (rHi - rLo) * (k * smmlv) > 10000 - rLo) :
    netAfterFspScaled smmlv (k * smmlv) < netAfterFspScaled smmlv (k * smmlv - 1) := by
  unfold netAfterFspScaled cappedIbc
  dsimp only
  have hmin1 : min (k * smmlv) (25 * smmlv) = k * smmlv := by
    exact Nat.min_eq_left (Nat.mul_le_mul_right smmlv hk)
  have hmin2 : min (k * smmlv - 1) (25 * smmlv) = k * smmlv - 1 := by
    have : k * smmlv - 1 ≤ 25 * smmlv := by
      have := Nat.mul_le_mul_right smmlv hk
      omega
    exact Nat.min_eq_left this
  rw [hmin1, hmin2, hhi, hlo]
  have hsub : 10000 * (k * smmlv - 1) = 10000 * (k * smmlv) - 10000 := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  have hsub2 : rLo * (k * smmlv - 1) = rLo * (k * smmlv) - rLo := by
    rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [hsub, hsub2]
  have hr1 : rHi * (k * smmlv) ≤ 10000 * (k * smmlv) := Nat.mul_le_mul_right _ (by omega)
  have hr2 : rLo * (k * smmlv) ≤ 10000 * (k * smmlv) := Nat.mul_le_mul_right _ (by omega)
  have hr3 : rLo ≤ rLo * (k * smmlv) := by
    calc rLo = rLo * 1 := (Nat.mul_one rLo).symm
    _ ≤ rLo * (k * smmlv) := Nat.mul_le_mul_left rLo hpos
  have hdiff : rHi * (k * smmlv) - rLo * (k * smmlv) = (rHi - rLo) * (k * smmlv) := by
    rw [Nat.sub_mul]
  omega

/-- **Universal 6-Cliff Theorem for Colombia's Fondo de Solidaridad Pensional (Ley 797/2003 Art. 8)**:
    For ANY statutory minimum wage `smmlv ≥ 100` COP, EVERY SINGLE ONE of the 6 FSP thresholds
    (`4, 16, 17, 18, 19, 20 SMMLV`) creates a strict net-pay drop on a `+$1 COP` salary raise! -/
theorem fsp_six_cliffs_universal (smmlv : Nat) (hs : smmlv ≥ 100) :
    netAfterFspScaled smmlv (4 * smmlv) < netAfterFspScaled smmlv (4 * smmlv - 1) ∧
    netAfterFspScaled smmlv (16 * smmlv) < netAfterFspScaled smmlv (16 * smmlv - 1) ∧
    netAfterFspScaled smmlv (17 * smmlv) < netAfterFspScaled smmlv (17 * smmlv - 1) ∧
    netAfterFspScaled smmlv (18 * smmlv) < netAfterFspScaled smmlv (18 * smmlv - 1) ∧
    netAfterFspScaled smmlv (19 * smmlv) < netAfterFspScaled smmlv (19 * smmlv - 1) ∧
    netAfterFspScaled smmlv (20 * smmlv) < netAfterFspScaled smmlv (20 * smmlv - 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply whole_base_cliff_lemma smmlv 4 0 100 (by omega) (by omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply whole_base_cliff_lemma smmlv 16 100 120 (by omega) (by omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply whole_base_cliff_lemma smmlv 17 120 140 (by omega) (by omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply whole_base_cliff_lemma smmlv 18 140 160 (by omega) (by omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply whole_base_cliff_lemma smmlv 19 160 180 (by omega) (by omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · omega
    · omega
  · apply whole_base_cliff_lemma smmlv 20 180 200 (by omega) (by omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · unfold fspRateBps; repeat (first | split | omega)
    · omega
    · omega

/-- **4 SMMLV Dead Zone**:
    Crossing `4 SMMLV` drops net pay by `4%` of 1 SMMLV; every salary in `[4 * smmlv, 4 * smmlv + (4 * smmlv) / 100]`
    yields strictly less net-after-FSP pay than earning `4 * smmlv - 1` (for any realistic `smmlv ≥ 10000`). -/
theorem fsp_4smmlv_dead_zone (smmlv salary : Nat) (hs : smmlv ≥ 10000)
    (hlo : 4 * smmlv ≤ salary) (hhi : salary ≤ 4 * smmlv + (4 * smmlv) / 100) :
    netAfterFspScaled smmlv salary < netAfterFspScaled smmlv (4 * smmlv - 1) := by
  unfold netAfterFspScaled cappedIbc fspRateBps
  dsimp only
  have hle25 : salary ≤ 25 * smmlv := by omega
  have hmin1 : min salary (25 * smmlv) = salary := Nat.min_eq_left hle25
  have hmin2 : min (4 * smmlv - 1) (25 * smmlv) = 4 * smmlv - 1 := Nat.min_eq_left (by omega)
  rw [hmin1, hmin2]
  repeat (first | split | omega)

/-- **Salario Integral IBC Cap (CST Art. 132 & Ley 797/2003 Art. 5)**:
    For Salario Integral (`salary ≥ 13 * smmlv`), the 70% IBC (`7 * salary / 10`) hits the
    `25 * smmlv` statutory cap iff `7 * salary ≥ 250 * smmlv` (≈ `35.714 SMMLV`). -/
theorem salario_integral_ibc_cap_threshold (smmlv salary : Nat) :
    (7 * salary) / 10 ≥ 25 * smmlv ↔ 7 * salary ≥ 250 * smmlv := by
  omega

end CoLaw.SeguridadSocial
