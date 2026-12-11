/-!
# CoLaw.ProcesalCpacaCgp — CGP Quantía Thresholds, Appealability Cliff & CPACA/Ley 1755 Deadlines

Formalizes key quantitative procedural boundaries in Colombia's **Código General del Proceso
(Ley 1564 de 2012)**, **CPACA (Ley 1437 de 2011)**, and **Ley Estatutaria 1755 de 2015**:

1. **CGP Art. 25 (*Cuantías*) & Art. 321 (*Apelación*)**:
   - *Mínima cuantía*: `≤ 40 SMMLV` → *única instancia* (no ordinary appeal!).
   - *Menor cuantía*: `(40, 150] SMMLV` → *primera instancia* (appealable).
   - *Mayor cuantía*: `> 150 SMMLV` → *primera instancia* before *Juez del Circuito* (appealable).
   Proves exact total partition, monotonicity, and the **`40 SMMLV + $1 COP` appealability cliff**.
2. **Ley 1755 de 2015 (CPACA Art. 14 — *Derecho de Petición*)**:
   - Documents & information: `10` business days (with positive administrative silence if unanswered!).
   - General petitions: `15` business days.
   - Consultations to authorities: `30` business days.
   - Extension cap (*Parágrafo*): strictly `≤ 2 ×` the initial statutory term.
3. **CPACA Art. 83 (*Silencio Administrativo Negativo*) & Art. 164 (*Caducidad*)**:
   - Negative administrative silence: `3` months.
   - *Nulidad y restablecimiento del derecho*: `4` months.
   - *Reparación directa* / *Controversias contractuales*: `24` months (`2` years).
-/

namespace CoLaw.ProcesalCpacaCgp

/-! ## Part 1: CGP Art. 25 Cuantías & Art. 321 Appealability Cliff -/

inductive Cuantia where
  | minima
  | menor
  | mayor
  deriving Repr, DecidableEq

/-- CGP Art. 25 statutory classification of claim value `claim` (in COP) given `smmlv`. -/
def classifyCuantia (smmlv claim : Nat) : Cuantia :=
  if claim ≤ 40 * smmlv then .minima
  else if claim ≤ 150 * smmlv then .menor
  else .mayor

/-- Under CGP Art. 17 & Art. 321, claims of *mínima cuantía* are tried in *única instancia*
    (non-appealable), while *menor* and *mayor cuantía* have *doble instancia* (appealable). -/
def isAppealable (smmlv claim : Nat) : Bool :=
  classifyCuantia smmlv claim != .minima

/-- 1. **Exact Partition & Mutual Exclusivity (CGP Art. 25)**:
    Every claim belongs to a unique `Cuantia` tier with zero gaps and zero overlaps. -/
theorem cuantia_exact_partition (smmlv claim : Nat) :
    (classifyCuantia smmlv claim = .minima ↔ claim ≤ 40 * smmlv) ∧
    (classifyCuantia smmlv claim = .menor ↔ 40 * smmlv < claim ∧ claim ≤ 150 * smmlv) ∧
    (classifyCuantia smmlv claim = .mayor ↔ 150 * smmlv < claim) := by
  unfold classifyCuantia
  by_cases h1 : claim ≤ 40 * smmlv
  · simp [h1]; omega
  · by_cases h2 : claim ≤ 150 * smmlv
    · simp [h1, h2]; omega
    · simp [h1, h2]; omega

/-- 2. **CGP Art. 321 `40 SMMLV` Appealability Cliff**:
    For any `smmlv > 0`, a claim of exact `40 * smmlv` has NO right of appeal (*única instancia*),
    whereas adding `+$1 COP` (`40 * smmlv + 1`) unlocks *doble instancia* (ordinary appeal). -/
theorem cgp_appealability_cliff (smmlv : Nat) (hs : smmlv > 0) :
    isAppealable smmlv (40 * smmlv) = false ∧
    isAppealable smmlv (40 * smmlv + 1) = true := by
  unfold isAppealable classifyCuantia
  have h2 : ¬ (40 * smmlv + 1 ≤ 40 * smmlv) := by omega
  have h3 : 40 * smmlv + 1 ≤ 150 * smmlv := by omega
  simp [h2, h3]

/-- 3. **Monotonicity of Appealability**: increasing a claim can never remove appealability. -/
theorem appealability_monotone (smmlv c₁ c₂ : Nat) (hle : c₁ ≤ c₂)
    (h : isAppealable smmlv c₁ = true) : isAppealable smmlv c₂ = true := by
  unfold isAppealable classifyCuantia at *
  repeat (first | split at h | split | simp at h ⊢ | omega)

/-! ## Part 2: Ley 1755 de 2015 (CPACA Art. 14 — Derecho de Petición) -/

inductive PetitionKind where
  | documentosInfo
  | general
  | consulta
  deriving Repr, DecidableEq

/-- Initial statutory business-day term under CPACA Art. 14 (Ley 1755 de 2015 Art. 1). -/
def petitionDays : PetitionKind → Nat
  | .documentosInfo => 10
  | .general => 15
  | .consulta => 30

/-- Maximum total business days allowed when authority invokes the Art. 14 Parágrafo extension
    (*"en ningún caso podrá exceder del doble del inicialmente previsto"*). -/
def petitionMaxExtendedDays (k : PetitionKind) : Nat :=
  2 * petitionDays k

/-- 4. **Strict Deadline Hierarchy & Extension Bounds (Ley 1755/2015 Art. 14)**. -/
theorem petition_deadline_hierarchy :
    petitionDays .documentosInfo < petitionDays .general ∧
    petitionDays .general < petitionDays .consulta ∧
    petitionMaxExtendedDays .documentosInfo = 20 ∧
    petitionMaxExtendedDays .general = 30 ∧
    petitionMaxExtendedDays .consulta = 60 := by
  decide +kernel

/-- Note: An extended general petition (`30` days) equals an unextended consultation (`30` days),
    while an extended document request (`20` days) still strictly precedes a consultation (`30` days). -/
theorem petition_extended_cross_comparison :
    petitionMaxExtendedDays .general = petitionDays .consulta ∧
    petitionMaxExtendedDays .documentosInfo < petitionDays .consulta := by
  decide +kernel

/-! ## Part 3: CPACA Art. 83 Silencio Negativo & Art. 164 Caducidad Windows -/

/-- CPACA statutory timelines in months. -/
def silencioNegativoMonths : Nat := 3
def caducidadNulidadRestablecimientoMonths : Nat := 4
def caducidadReparacionDirectaMonths : Nat := 24
def caducidadContractualMonths : Nat := 24

/-- 5. **Strict Ordering of Administrative Silence & Judicial Caducidad (CPACA Arts. 83 & 164)**. -/
theorem cpaca_timeline_ordering :
    silencioNegativoMonths < caducidadNulidadRestablecimientoMonths ∧
    caducidadNulidadRestablecimientoMonths < caducidadReparacionDirectaMonths ∧
    caducidadReparacionDirectaMonths = caducidadContractualMonths ∧
    caducidadReparacionDirectaMonths = 6 * caducidadNulidadRestablecimientoMonths := by
  decide +kernel

end CoLaw.ProcesalCpacaCgp
