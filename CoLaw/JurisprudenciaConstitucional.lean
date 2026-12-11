import CoLaw.ReformaPensional2381

/-!
# CoLaw.JurisprudenciaConstitucional — Corte Constitucional vs. Literal Statutory Divergences (Level 3.5)

Formalizes exact mathematical divergences between literal statutory text and binding
**Corte Constitucional** jurisprudence (mirroring Level 3.5 jurisprudence modeling):

1. **Sentencia C-197 de 2023 vs. Literal Ley 100 de 1993 Art. 33**:
   - Literal Ley 100 Art. 33 (as amended by Ley 797/2003 Art. 9): `1,300` weeks for BOTH women and men.
   - Binding **Sentencia C-197 de 2023**: declared the `1,300`-week requirement for women *inexequible*
     with deferred effects starting Jan 1, 2026, reducing women's minimum weeks down to `1,000`
     (a `300`-week / `~5.77`-year divergence!).
2. **Ley 2381 de 2024 Art. 36 (*Beneficio de Semanas por Hijos*)**:
   - Reduces women's required weeks by `50` weeks per child, capped at `3` children (`max 150` weeks).
   - Combined with the `1,000`-week floor (2036+), proves exact lower bound `850` weeks (`∀ children : Nat`).
3. **Ley 2381 de 2024 Art. 75 (*Régimen de Transición*)**:
   - Protects workers under Ley 100 iff they had `≥ 750` weeks (women) or `≥ 900` weeks (men)
     upon entry into force — proving the exact `150`-week gender gap and exact 1-week boundary cliff
     (`749` vs `750` weeks for women; `899` vs `900` weeks for men).
-/

namespace CoLaw.JurisprudenciaConstitucional

inductive Gender where
  | woman
  | man
  deriving Repr, DecidableEq

/-- Literal Ley 100 Art. 33 / Ley 797 Art. 9 minimum contribution weeks (pre-C-197/2023). -/
def literalLey100MinWeeks (_ : Gender) : Nat := 1300

/-- Binding Corte Constitucional Sentencia C-197/2023 (and Ley 2381 Art. 32) minimum weeks in year `y`. -/
def constitutionalMinWeeks (g : Gender) (year : Nat) : Nat :=
  match g with
  | .man => 1300
  | .woman => CoLaw.ReformaPensional2381.womenMinWeeks year

/-- Effective minimum weeks for women after Ley 2381 Art. 36 child credit (`50` weeks/child, max `3` children). -/
def womenEffectiveWeeks (year children : Nat) : Nat :=
  CoLaw.ReformaPensional2381.womenMinWeeks year - 50 * min children 3

/-- 1. **Sentencia C-197/2023 Divergence Theorem**:
    From 2036 onward, the binding constitutional rule diverges from literal Ley 100 Art. 33
    by exactly **`300` weeks** for women (`1,300 → 1,000`), while leaving men's `1,300` weeks unchanged. -/
theorem c197_2023_divergence_300_weeks (y : Nat) (hy : y ≥ 2036) :
    literalLey100MinWeeks .woman - constitutionalMinWeeks .woman y = 300 ∧
    constitutionalMinWeeks .man y = literalLey100MinWeeks .man := by
  unfold literalLey100MinWeeks constitutionalMinWeeks
  dsimp only
  have hw := CoLaw.ReformaPensional2381.women_weeks_convergence_2036 y hy
  rw [hw]
  omega

/-- 2. **Ley 2381 Art. 36 Child-Credit Floor (`850` Weeks)**:
    For ANY number of children `k : Nat`, a woman's required weeks in 2036+ is bounded below
    by **`850` weeks** (`1000 - 150`), and saturates at `k ≥ 3` (`∀ k ≥ 3, eff k = 850`). -/
theorem art36_child_credit_floor (y children : Nat) (hy : y ≥ 2036) :
    womenEffectiveWeeks y children ≥ 850 ∧
    (children ≥ 3 → womenEffectiveWeeks y children = 850) := by
  unfold womenEffectiveWeeks
  have hw := CoLaw.ReformaPensional2381.women_weeks_convergence_2036 y hy
  rw [hw]
  omega

/-- 3. **Maximum Total Divergence (`450` Weeks vs Literal Ley 100)**:
    A mother of `3+` children in 2036+ requires `850` weeks instead of literal Ley 100's `1,300`
    weeks — an exact **`450`-week** (`34.6%`) statutory reduction. -/
theorem max_women_reduction_450_weeks :
    literalLey100MinWeeks .woman - womenEffectiveWeeks 2036 3 = 450 := by
  decide +kernel

/-! ## Ley 2381 Art. 75 Régimen de Transición -/

/-- Whether an affiliate qualifies for the Ley 2381 Art. 75 transition regime (stays in Ley 100). -/
def inTransitionRegime (g : Gender) (weeks : Nat) : Bool :=
  match g with
  | .woman => weeks ≥ 750
  | .man => weeks ≥ 900

/-- 4. **Art. 75 Exact Transition Thresholds & 150-Week Gender Gap**:
    For every `weeks ∈ [750, 899]`, a woman qualifies for the Ley 100 transition regime
    while a man with the exact same contribution history is mandatorily moved to Ley 2381. -/
theorem art75_transition_gender_band (weeks : Nat) (hlo : 750 ≤ weeks) (hhi : weeks < 900) :
    inTransitionRegime .woman weeks = true ∧
    inTransitionRegime .man weeks = false := by
  unfold inTransitionRegime
  simp [hlo, Nat.not_le.mpr hhi]

/-- Exact 1-week cliff boundaries for both genders (`749 → 750` and `899 → 900`). -/
theorem art75_one_week_cliffs :
    inTransitionRegime .woman 749 = false ∧
    inTransitionRegime .woman 750 = true ∧
    inTransitionRegime .man 899 = false ∧
    inTransitionRegime .man 900 = true := by
  decide +kernel

end CoLaw.JurisprudenciaConstitucional
