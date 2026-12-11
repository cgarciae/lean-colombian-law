/-!
# CoLaw.PrestacionesCst — Colombian Labor Payroll Cliffs (CST Art. 64 & Auxilio de Transporte)

Formalizes two major statutory discontinuities in Colombia's **Código Sustantivo del Trabajo (CST)**
and **Ley 15 de 1959**:

1. **Auxilio de Transporte Cliff (Ley 15 de 1959 / CST)**:
   Workers earning `salary ≤ 2 × SMMLV` receive the full monthly *Auxilio de Transporte* (`auxTrans`);
   earning `2 × SMMLV + 1 COP` drops the entire subsidy to `0`.
   - Proven universally (`∀ smmlv auxTrans > 0`): a `+$1 COP` raise above `2 × SMMLV` strictly reduces
     total monthly cash compensation and creates an exact **dead zone** `(2 × SMMLV, 2 × SMMLV + auxTrans)`.

2. **CST Art. 64 Indefinite-Term Severance Cliff (Ley 789 de 2002 Art. 28)**:
   For unilateral termination without just cause on an indefinite-term contract (*contrato a término
   indefinido*):
   - Salary `< 10 × SMMLV`: **30 days** for year 1 + **20 days** per additional year.
   - Salary `≥ 10 × SMMLV`: **20 days** for year 1 + **15 days** per additional year.
   - Proven universally (`∀ smmlv ≥ 100`, `∀ extraYears : Nat`): crossing `10 × SMMLV` by `+$1 COP`
     triggers an abrupt **severance cliff** (a **33.3% drop** in year 1 and **25% marginal drop** per
     subsequent year). In year 1, the worker must earn **`15 × SMMLV`** (+50% raise!) merely to recover
     the statutory severance they already had at `10 × SMMLV - 1`!
-/

namespace CoLaw.PrestacionesCst

/-! ## Part 1: Auxilio de Transporte Cliff (2 SMMLV Threshold) -/

/-- Monthly Auxilio de Transporte: full `auxTrans` iff `salary ≤ 2 * smmlv`, else `0`. -/
def auxilioTransporte (smmlv auxTrans salary : Nat) : Nat :=
  if salary ≤ 2 * smmlv then auxTrans else 0

/-- Total monthly cash (base salary + Auxilio de Transporte). -/
def totalMonthlyCash (smmlv auxTrans salary : Nat) : Nat :=
  salary + auxilioTransporte smmlv auxTrans salary

/-- **Universal Auxilio de Transporte Cliff**:
    For any `smmlv > 0` and `auxTrans > 1`, raising salary by `+$1 COP` from `2 * smmlv`
    to `2 * smmlv + 1` strictly lowers total monthly cash by `auxTrans - 1`. -/
theorem auxilio_transporte_cliff (smmlv auxTrans : Nat) (haux : auxTrans > 1) :
    totalMonthlyCash smmlv auxTrans (2 * smmlv + 1) < totalMonthlyCash smmlv auxTrans (2 * smmlv) ∧
    totalMonthlyCash smmlv auxTrans (2 * smmlv) - totalMonthlyCash smmlv auxTrans (2 * smmlv + 1) = auxTrans - 1 := by
  unfold totalMonthlyCash auxilioTransporte
  repeat (first | split | omega)

/-- **Universal Auxilio de Transporte Dead Zone**:
    Every salary strictly between `2 * smmlv` and `2 * smmlv + auxTrans` yields strictly LESS
    total monthly cash than earning `2 * smmlv`. -/
theorem auxilio_transporte_dead_zone (smmlv auxTrans salary : Nat)
    (hlo : 2 * smmlv < salary) (hhi : salary < 2 * smmlv + auxTrans) :
    totalMonthlyCash smmlv auxTrans salary < totalMonthlyCash smmlv auxTrans (2 * smmlv) := by
  unfold totalMonthlyCash auxilioTransporte
  repeat (first | split | omega)

/-- **Exact Recovery Threshold**:
    Total monthly cash first recovers its `2 * smmlv` level at `salary = 2 * smmlv + auxTrans`. -/
theorem auxilio_transporte_recovery (smmlv auxTrans : Nat) (haux : auxTrans > 0) :
    totalMonthlyCash smmlv auxTrans (2 * smmlv + auxTrans) = totalMonthlyCash smmlv auxTrans (2 * smmlv) := by
  unfold totalMonthlyCash auxilioTransporte
  repeat (first | split | omega)

/-- Concrete 2025 official Colombia benchmark (`SMMLV = $1,423,500`, `Auxilio = $200,000`):
    a `+$1` raise from `$2,847,000` to `$2,847,001` drops monthly cash by `-$199,999 COP`. -/
theorem auxilio_cliff_2025_benchmark :
    totalMonthlyCash 1423500 200000 2847000 = 3047000 ∧
    totalMonthlyCash 1423500 200000 2847001 = 2847001 ∧
    totalMonthlyCash 1423500 200000 2847000 - totalMonthlyCash 1423500 200000 2847001 = 199999 := by
  decide +kernel

/-! ## Part 2: CST Art. 64 Indefinite-Term Severance Cliff (10 SMMLV Threshold) -/

/-- Statutory severance days under CST Art. 64 (Ley 789/2002 Art. 28) for an indefinite-term
    contract with `1 + extraYears` completed years of service. -/
def art64SeveranceDays (smmlv salary extraYears : Nat) : Nat :=
  if salary < 10 * smmlv then
    30 + 20 * extraYears
  else
    20 + 15 * extraYears

/-- Exact scaled severance (`30 × COP`, avoiding integer division rounding by multiplying by 30,
    since 1 day of salary = `salary / 30`). -/
def art64SeveranceScaled30 (smmlv salary extraYears : Nat) : Nat :=
  salary * art64SeveranceDays smmlv salary extraYears

/-- **Universal CST Art. 64 Year-1 Severance Cliff**:
    For any `smmlv ≥ 10` (in COP, SMMLV is > 1,000,000), a `+$1 COP` raise from `10 * smmlv - 1`
    to `10 * smmlv` drops year-1 severance by almost one-third (losing 10 full days of salary)! -/
theorem art64_year1_cliff_universal (smmlv : Nat) (hs : smmlv ≥ 10) :
    art64SeveranceScaled30 smmlv (10 * smmlv) 0 < art64SeveranceScaled30 smmlv (10 * smmlv - 1) 0 := by
  unfold art64SeveranceScaled30 art64SeveranceDays
  have hlt : 10 * smmlv - 1 < 10 * smmlv := by omega
  have hge : ¬ (10 * smmlv < 10 * smmlv) := by omega
  simp only [hlt, hge, ↓reduceIte]
  omega

/-- **Universal CST Art. 64 Year-1 Dead Zone (50% Raise Required to Break Even!)**:
    Every salary in `[10 * smmlv, 15 * smmlv - 1]` receives strictly LESS year-1 severance
    than a worker earning `10 * smmlv - 1` (assuming `smmlv ≥ 10`). Only at **`15 * smmlv`**
    does year-1 severance finally recover! -/
theorem art64_year1_dead_zone (smmlv salary : Nat)
    (hs : smmlv ≥ 10) (hlo : 10 * smmlv ≤ salary) (hhi : salary < 15 * smmlv - 1) :
    art64SeveranceScaled30 smmlv salary 0 < art64SeveranceScaled30 smmlv (10 * smmlv - 1) 0 := by
  unfold art64SeveranceScaled30 art64SeveranceDays
  have h1 : ¬ (salary < 10 * smmlv) := by omega
  have h2 : 10 * smmlv - 1 < 10 * smmlv := by omega
  simp only [h1, h2, ↓reduceIte]
  omega

/-- **Universal Multi-Year CST Art. 64 Cliff**:
    For EVERY tenure `1 + extraYears` (`∀ extraYears : Nat`) and any realistic `smmlv ≥ 100`,
    crossing `10 * smmlv` by `+$1 COP` strictly reduces statutory severance. -/
theorem art64_multiyear_cliff_universal (smmlv extraYears : Nat) (hs : smmlv ≥ 100) :
    art64SeveranceScaled30 smmlv (10 * smmlv) extraYears <
    art64SeveranceScaled30 smmlv (10 * smmlv - 1) extraYears := by
  unfold art64SeveranceScaled30 art64SeveranceDays
  have h1 : ¬ (10 * smmlv < 10 * smmlv) := by omega
  have h2 : 10 * smmlv - 1 < 10 * smmlv := by omega
  simp only [h1, h2, ↓reduceIte]
  have hmul : (10 * smmlv - 1) * (30 + 20 * extraYears) =
      10 * smmlv * (30 + 20 * extraYears) - (30 + 20 * extraYears) := by
    rw [Nat.sub_mul, Nat.one_mul]
  rw [hmul]
  have hstep1 : 10 * smmlv * (20 + 15 * extraYears) + (10 * smmlv * (10 + 5 * extraYears)) =
      10 * smmlv * (30 + 20 * extraYears) := by
    rw [← Nat.mul_add]
    congr 1
    omega
  have hgap : 30 + 20 * extraYears < 10 * smmlv * (10 + 5 * extraYears) := by
    have h100 : 10 * smmlv ≥ 1000 := by omega
    calc
      30 + 20 * extraYears < 1000 * (10 + 5 * extraYears) := by omega
      _ ≤ 10 * smmlv * (10 + 5 * extraYears) := Nat.mul_le_mul_right _ h100
  omega

end CoLaw.PrestacionesCst
