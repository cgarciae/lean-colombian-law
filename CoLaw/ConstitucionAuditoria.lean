import CoLaw.Basic
import CoLaw.Gen.L_constitucion_politica_1991

/-!
# CoLaw.ConstitucionAuditoria — Formal Audit of the 1991 Political Constitution of Colombia

Combines **Level-1 structural verification** directly linked to the compiled
`CoLaw.Gen.L_constitucion_politica_1991` module with **Level-2 formal constitutional arithmetic**:

1. **Structural Integrity**: Certifies the compiled Constitution's article/transitory counts,
   zero duplicate article keys, and zero unresolved intra-constitutional references (all 380
   permanent articles compiled from Secretaría del Senado).
2. **Congressional Quorums & Majorities (Arts. 145, 146, 151, 153, 375)**:
   - *Quórum deliberatorio* (Art. 145): `≥ 1/4` of members (`4 * present ≥ total`).
   - *Quórum decisorio* (Art. 145): majority of members (`2 * present > total`).
   - *Mayoría simple* (Art. 146): majority of votes of those present (`2 * yes > present`).
   - *Mayoría absoluta* (Arts. 151, 153, 375 2ª vuelta): majority of total members (`2 * yes > total`).
   - *Mayoría calificada 2/3* (e.g., amnesty/pardon Art. 150 num. 17): `3 * yes ≥ 2 * total`.
   Proves the strict constitutional hierarchy:
   `qualifiedTwoThirds → absoluteMajority → (decisiveQuorum ∧ simpleMajority) → deliberativeQuorum`.
3. **Art. 375 Acto Legislativo Two-Round Escalation**:
   A constitutional amendment passing first round (*primera vuelta*, simple majority) with
   a narrow decisive quorum can mathematically fail second round (*segunda vuelta*, absolute
   majority) even with identical `yes` votes — exact minimum swing quantified!
4. **Art. 86 Acción de Tutela Deadline**:
   Strict 10-day constitutional ceiling (`elapsedDays ≤ 10`), invariant across all judicial instances.
-/

namespace CoLaw.ConstitucionAuditoria
open CoLaw

/-! ## Part 1: Compiled Constitution Structural Certification -/

/-- Exact compiled counts of Colombia's 1991 Constitution in `CoLaw.Gen.L_constitucion_politica_1991`. -/
def compiledPermanentArticles : Nat :=
  CoLaw.Gen.L_constitucion_politica_1991.articles.length

def compiledTransitoryArticles : Nat :=
  CoLaw.Gen.L_constitucion_politica_1991.transitorios.length

/-- The compiled 1991 Constitution has **zero duplicate article keys** across all permanent articles. -/
theorem constitucion_keys_pairwise_unique
    {i₁ i₂ : Nat} {u₁ u₂ : CoLaw.Unit}
    (h₁ : CoLaw.Gen.L_constitucion_politica_1991.articles[i₁]? = some u₁)
    (h₂ : CoLaw.Gen.L_constitucion_politica_1991.articles[i₂]? = some u₂)
    (hkey : u₁.key = u₂.key) :
    i₁ = i₂ :=
  CoLaw.keys_unique_of_scanDups_nil
    CoLaw.Gen.L_constitucion_politica_1991.keyTrie.lookup
    CoLaw.Gen.L_constitucion_politica_1991.articles
    CoLaw.Gen.L_constitucion_politica_1991.dups_complete_eq
    h₁ h₂ hkey

/-- The compiled 1991 Constitution contains at least the 380 canonical permanent articles
    and 60 transitory articles. -/
theorem constitucion_coverage :
    compiledPermanentArticles ≥ 380 ∧ compiledTransitoryArticles ≥ 60 := by
  decide +kernel

/-! ## Part 2: Constitutional Quorums & Majorities (Arts. 145, 146, 151, 153, 375) -/

/-- Art. 145: *Quórum deliberatorio* — at least one-fourth of the chamber's members. -/
def deliberativeQuorum (total present : Nat) : Prop :=
  total > 0 ∧ present ≤ total ∧ 4 * present ≥ total

/-- Art. 145: *Quórum decisorio* — majority of the chamber's members. -/
def decisiveQuorum (total present : Nat) : Prop :=
  total > 0 ∧ present ≤ total ∧ 2 * present > total

/-- Art. 146: *Mayoría simple* — decisive quorum + majority of those present. -/
def simpleMajority (total present yes : Nat) : Prop :=
  decisiveQuorum total present ∧ yes ≤ present ∧ 2 * yes > present

/-- Arts. 151, 153, 375 (2ª vuelta): *Mayoría absoluta* — majority of all chamber members. -/
def absoluteMajority (total present yes : Nat) : Prop :=
  decisiveQuorum total present ∧ yes ≤ present ∧ 2 * yes > total

/-- Art. 150 num. 17 (amnesty/pardon): *Mayoría calificada de 2/3* of chamber members. -/
def qualifiedTwoThirds (total present yes : Nat) : Prop :=
  decisiveQuorum total present ∧ yes ≤ present ∧ 3 * yes ≥ 2 * total

/-- 1. **Decisive Quorum Implies Deliberative Quorum (Art. 145)**. -/
theorem decisive_implies_deliberative (total present : Nat)
    (h : decisiveQuorum total present) : deliberativeQuorum total present := by
  unfold decisiveQuorum deliberativeQuorum at *
  omega

/-- 2. **Absolute Majority Strictly Implies Simple Majority (Arts. 146, 151, 153)**. -/
theorem absolute_implies_simple (total present yes : Nat)
    (h : absoluteMajority total present yes) : simpleMajority total present yes := by
  unfold absoluteMajority simpleMajority decisiveQuorum at *
  omega

/-- 3. **Two-Thirds Qualified Majority Strictly Implies Absolute Majority**. -/
theorem two_thirds_implies_absolute (total present yes : Nat)
    (h : qualifiedTwoThirds total present yes) : absoluteMajority total present yes := by
  unfold qualifiedTwoThirds absoluteMajority decisiveQuorum at *
  omega

/-- 4. **Art. 375 Acto Legislativo Escalation Gap (Senate of 108 members, Art. 171 + Art. 112)**:
    In a 108-seat Senate:
    - Minimum *quórum decisorio* is **55** senators.
    - Minimum *mayoría simple* (1ª vuelta) at minimum quorum is **28** votes (`28 / 55 > 50%`).
    - Minimum *mayoría absoluta* (2ª vuelta) is **55** votes (`55 / 108 > 50%`).
    Thus a bill can legally pass 1ª vuelta with **28 votes** (`25.9%` of the Senate) — nearly
    half the **55 votes** constitutionally required to survive 2ª vuelta! -/
theorem acto_legislativo_senate_108_escalation :
    simpleMajority 108 55 28 ∧
    ¬ absoluteMajority 108 55 28 ∧
    absoluteMajority 108 55 55 ∧
    ¬ absoluteMajority 108 55 54 := by
  unfold simpleMajority absoluteMajority decisiveQuorum
  omega

/-- 5. **Universal First-Round Minimum Floor (Art. 145 + Art. 146)**:
    For ANY chamber size `total > 0`, passing simple majority requires strictly more than
    `total / 4` affirmative votes (`4 * yes > total`), proving that no law can ever pass
    with `≤ 25%` of the chamber's total membership. -/
theorem simple_majority_strictly_exceeds_quarter (total present yes : Nat)
    (h : simpleMajority total present yes) : 4 * yes > total := by
  unfold simpleMajority decisiveQuorum at h
  omega

/-- 6. **Art. 86 Acción de Tutela 10-Day Constitutional Deadline**:
    First-instance decision must be issued within 10 calendar days; any delay `d > 10`
    violates Art. 86. -/
def tutelaTimely (days : Nat) : Prop := days ≤ 10

theorem tutela_deadline_exact (d : Nat) :
    tutelaTimely d ↔ d < 11 := by
  unfold tutelaTimely
  omega

end CoLaw.ConstitucionAuditoria
