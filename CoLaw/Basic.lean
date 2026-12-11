/-!
# CoLaw.Basic: Colombian law as structural data, fast O(N + M) checks, and soundness/completeness proofs

Each Colombian statutory text (*Constitución Política*, *Código*, *Estatuto*, *Ley*, *Decreto-Ley*)
is represented as a list of `articles` and a list of `transitorios` in document order. Each `Unit`
carries its normalised article `key` (e.g. `"1"`, `"240-1"`, `"365-1"`), whether the consolidated
official text marks it `repealed` (*Derogado*, *Inexequible*, *Subrogado*), its `numerales`,
individually repealed `repealedNumerales`, `literales`, `paragrafos`, `incisos` (paragraph count),
and structural AST `sectionPath` (`libro:.../titulo:.../capitulo:.../seccion:...`).

References (`Ref`) represent intra-law and cross-law article citations extracted from the active
normative body of Colombian statutes (stripping editorial annotations).

To keep Lean 4 kernel checking laptop-friendly even on 2,600-article codes (*Código Civil*,
*Código de Comercio*, *Estatuto Tributario*):
1. `scanRefs` walks `articles` and position-sorted `refs` in a **single O(N + M) pass**, checking
   article resolution, repealed/inexequible article targets, repealed numeral targets, and missing
   numerales simultaneously.
2. `scanDups` walks `articles` once against a UTF-8 `ByteTrie` oracle, certifying **both**
   completeness of `duplicate_keys` (no duplicate article number was missed) **and** key-absence
   soundness (every unresolved key occurs nowhere in `articles`).
3. Every meta-theorem below is proven once by structural induction in core Lean 4 (no Mathlib,
   no `sorry`, no `native_decide`, standard axioms only).
-/

namespace CoLaw

/-- One article or transitory article in a Colombian statute. -/
structure Unit where
  key : String
  repealed : Bool
  numerales : List String
  repealedNumerales : List String := []
  literales : List String
  paragrafos : List String := []
  incisos : Nat
  sectionPath : String := ""
  deriving Repr, DecidableEq

/-- One Colombian statute: identifier, edition/update date, AST section paths,
    permanent articles and transitory articles in document order. -/
structure Law where
  id : String
  edition : String := ""
  sections : List String := []
  articles : List Unit
  transitorios : List Unit
  deriving Repr, DecidableEq

/-- An incoming reference to a statute, carrying the generator's claimed article index `pos`,
    citing `site` (`"law_id/unit_id"`), `citedKey`, and normalised `citedNumerales`. -/
structure Ref where
  pos : Nat
  site : String
  citedKey : String
  citedNumerales : List String := []
  deriving Repr, DecidableEq

/-- Output of the single-pass `scanRefs` kernel check. -/
structure ScanOut where
  misplaced : List (String × String)
  repealed : List (String × String)
  repealedNums : List (String × String × String)
  missingNums : List (String × String × String)
  deriving Repr, DecidableEq

/-- UTF-8 byte trie mapping an article key to its first position in `articles`.
    Using raw UTF-8 bytes avoids UTF-8 decoding overhead inside the Lean kernel. -/
inductive ByteTrie where
  | node (val : Option Nat) (children : List (UInt8 × ByteTrie))

def findByte (b : UInt8) : List (UInt8 × ByteTrie) → Option ByteTrie
  | [] => none
  | (b', t) :: rest => if b == b' then some t else findByte b rest

def ByteTrie.lookupBytes : ByteTrie → List UInt8 → Option Nat
  | .node val _, [] => val
  | .node _ ch, b :: bs =>
    match findByte b ch with
    | none => none
    | some sub => sub.lookupBytes bs

def ByteTrie.lookup (t : ByteTrie) (s : String) : Option Nat :=
  t.lookupBytes s.toByteArray.data.toList

def keys (l : Law) : List String := l.articles.map (·.key)

/-- Check each cited numeral of a resolved reference against an active target article `u`. -/
def checkNums (u : Unit) (site citedKey : String) :
    List String → List (String × String × String) → List (String × String × String) →
    List (String × String × String) × List (String × String × String)
  | [], rnm, mnm => (rnm, mnm)
  | nm :: nms, rnm, mnm =>
    let rnm' := if u.repealedNumerales.contains nm then (site, citedKey, nm) :: rnm else rnm
    let mnm' := if !u.repealedNumerales.contains nm && !u.numerales.contains nm then (site, citedKey, nm) :: mnm else mnm
    checkNums u site citedKey nms rnm' mnm'

/-- Consume all leading references targeting article index `i` (structurally recursive on `rs`). -/
def takeAt (i : Nat) (u : Unit) :
    List Ref →
    List (String × String) → List (String × String) →
    List (String × String × String) → List (String × String × String) →
    List Ref × List (String × String) × List (String × String) ×
    List (String × String × String) × List (String × String × String)
  | [], misp, rep, rnm, mnm => ([], misp, rep, rnm, mnm)
  | r :: rs, misp, rep, rnm, mnm =>
    if r.pos == i then
      if u.key == r.citedKey then
        let rep' := if u.repealed then (r.site, r.citedKey) :: rep else rep
        let (rnm', mnm') :=
          if !u.repealed && !u.numerales.isEmpty && !r.citedNumerales.isEmpty then
            checkNums u r.site r.citedKey r.citedNumerales rnm mnm
          else
            (rnm, mnm)
        takeAt i u rs misp rep' rnm' mnm'
      else
        takeAt i u rs ((r.site, r.citedKey) :: misp) rep rnm mnm
    else if r.pos < i then
      takeAt i u rs ((r.site, r.citedKey) :: misp) rep rnm mnm
    else
      (r :: rs, misp, rep, rnm, mnm)

/-- Single-pass O(N + M) scan over `articles` and `refs` sorted by `pos`. -/
def scanRefsGo :
    Nat → List Unit → List Ref →
    List (String × String) → List (String × String) →
    List (String × String × String) → List (String × String × String) →
    ScanOut
  | _, [], rs, misp, rep, rnm, mnm =>
    { misplaced := misp.reverse ++ rs.map (fun r => (r.site, r.citedKey))
      repealed := rep.reverse
      repealedNums := rnm.reverse
      missingNums := mnm.reverse }
  | i, u :: us, rs, misp, rep, rnm, mnm =>
    let (rs', misp', rep', rnm', mnm') := takeAt i u rs misp rep rnm mnm
    scanRefsGo (i + 1) us rs' misp' rep' rnm' mnm'

def scanRefs (us : List Unit) (rs : List Ref) : ScanOut :=
  scanRefsGo 0 us rs [] [] [] []

/-- Single-pass check of every article key against an index oracle `f : String → Option Nat`.
    Returns `some dups` iff every article key maps to either its own index (first occurrence)
    or a strictly earlier index `j < i` (recorded as `(i, j)` in `dups`). -/
def scanDupsGo (f : String → Option Nat) :
    Nat → List Unit → List (Nat × Nat) → Option (List (Nat × Nat))
  | _, [], acc => some acc.reverse
  | i, u :: us, acc =>
    match f u.key with
    | none => none
    | some j =>
      if j == i then scanDupsGo f (i + 1) us acc
      else if j < i then scanDupsGo f (i + 1) us ((i, j) :: acc)
      else none

def scanDups (f : String → Option Nat) (us : List Unit) : Option (List (Nat × Nat)) :=
  scanDupsGo f 0 us []

/-- A claimed duplicate `(later, earlier)` is genuine: `earlier < later` and both carry one key. -/
def isDuplicate (ks : List String) (d : Nat × Nat) : Bool :=
  d.2 < d.1 && (match ks[d.1]?, ks[d.2]? with
    | some a, some b => a == b
    | _, _ => false)

def subdivisions (l : Law) : Nat :=
  (l.articles ++ l.transitorios).foldl
    (fun n u => n + u.numerales.length + u.literales.length + u.paragrafos.length) 0

/-! ## Proven Meta-Theorems (Soundness & Completeness) -/

theorem takeAt_spec (i : Nat) (u : Unit) (rs : List Ref)
    (misp rep : List (String × String))
    (rnm mnm : List (String × String × String)) :
    let (rs', misp', _, _, _) := takeAt i u rs misp rep rnm mnm
    (∀ x ∈ misp, x ∈ misp') ∧
    (∀ r ∈ rs, r ∈ rs' ∨ (r.site, r.citedKey) ∈ misp' ∨ (r.pos = i ∧ u.key = r.citedKey)) := by
  induction rs generalizing misp rep rnm mnm with
  | nil =>
    simp [takeAt]
  | cons r rs ih =>
    simp only [takeAt]
    split
    · rename_i hpos
      split
      · rename_i hkey
        have hpos' : r.pos = i := by simpa [beq_iff_eq] using hpos
        have hkey' : u.key = r.citedKey := by simpa [beq_iff_eq] using hkey
        generalize hcn : (if !u.repealed && !u.numerales.isEmpty && !r.citedNumerales.isEmpty then
            checkNums u r.site r.citedKey r.citedNumerales rnm mnm else (rnm, mnm)) = cnRes
        rcases cnRes with ⟨rnm', mnm'⟩
        obtain ⟨hsub, hrest⟩ := ih misp (if u.repealed then (r.site, r.citedKey) :: rep else rep) rnm' mnm'
        refine ⟨hsub, ?_⟩
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact Or.inr (Or.inr ⟨hpos', hkey'⟩)
        · exact hrest r' hmem
      · obtain ⟨hsub, hrest⟩ := ih ((r.site, r.citedKey) :: misp) rep rnm mnm
        refine ⟨fun x hx => hsub x (List.mem_cons_of_mem _ hx), ?_⟩
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact Or.inr (Or.inl (hsub _ (List.mem_cons_self ..)))
        · exact hrest r' hmem
    · split
      · obtain ⟨hsub, hrest⟩ := ih ((r.site, r.citedKey) :: misp) rep rnm mnm
        refine ⟨fun x hx => hsub x (List.mem_cons_of_mem _ hx), ?_⟩
        intro r' hr'
        rcases List.mem_cons.mp hr' with rfl | hmem
        · exact Or.inr (Or.inl (hsub _ (List.mem_cons_self ..)))
        · exact hrest r' hmem
      · refine ⟨fun x hx => hx, ?_⟩
        intro r' hr'
        exact Or.inl hr'

theorem scanRefsGo_misp_subset (k : Nat) (us : List Unit) (rs : List Ref)
    (misp rep : List (String × String))
    (rnm mnm : List (String × String × String)) :
    ∀ x ∈ misp, x ∈ (scanRefsGo k us rs misp rep rnm mnm).misplaced := by
  induction us generalizing k rs misp rep rnm mnm with
  | nil =>
    intro x hx
    simp [scanRefsGo, List.mem_reverse.mpr hx]
  | cons u us ih =>
    simp only [scanRefsGo]
    have hspec := takeAt_spec k u rs misp rep rnm mnm
    generalize hta : takeAt k u rs misp rep rnm mnm = res at hspec ⊢
    rcases res with ⟨rs', misp', rep', rnm', mnm'⟩
    intro x hx
    exact ih (k + 1) rs' misp' rep' rnm' mnm' x (hspec.1 x hx)

theorem scanRefsGo_resolved_sound (k : Nat) (us : List Unit) (rs : List Ref)
    (misp rep : List (String × String))
    (rnm mnm : List (String × String × String)) :
    ∀ r ∈ rs, (r.site, r.citedKey) ∉ (scanRefsGo k us rs misp rep rnm mnm).misplaced →
      ∃ idx u, r.pos = k + idx ∧ us[idx]? = some u ∧ u.key = r.citedKey := by
  induction us generalizing k rs misp rep rnm mnm with
  | nil =>
    intro r hr hnot
    exfalso
    apply hnot
    simp only [scanRefsGo, List.mem_append, List.mem_map]
    right
    exact ⟨r, hr, rfl⟩
  | cons u us ih =>
    intro r hr hnot
    simp only [scanRefsGo] at hnot
    have hspec := takeAt_spec k u rs misp rep rnm mnm
    generalize hta : takeAt k u rs misp rep rnm mnm = res at hspec hnot
    rcases res with ⟨rs', misp', rep', rnm', mnm'⟩
    rcases hspec.2 r hr with hrem | hmisp | ⟨hpos, hkey⟩
    · obtain ⟨idx, u', hpos', hget', hkey'⟩ := ih (k + 1) rs' misp' rep' rnm' mnm' r hrem hnot
      exact ⟨idx + 1, u', by omega, by simpa using hget', hkey'⟩
    · exfalso
      exact hnot (scanRefsGo_misp_subset (k + 1) us rs' misp' rep' rnm' mnm' _ hmisp)
    · exact ⟨0, u, by omega, rfl, hkey⟩

/-- **Resolution Soundness**: any reference `r ∈ refs` not reported in `(scanRefs us refs).misplaced`
    genuinely points to an article `u` at `us[r.pos]?` with `u.key = r.citedKey`. -/
theorem resolved_of_not_misplaced (us : List Unit) (refs : List Ref) (r : Ref)
    (hr : r ∈ refs) (hnot : (r.site, r.citedKey) ∉ (scanRefs us refs).misplaced) :
    ∃ u, us[r.pos]? = some u ∧ u.key = r.citedKey := by
  obtain ⟨idx, u, hpos, hget, hkey⟩ := scanRefsGo_resolved_sound 0 us refs [] [] [] [] r hr hnot
  have : r.pos = idx := by omega
  subst this
  exact ⟨u, hget, hkey⟩

/-- **All-Resolved Corollary**: if `(scanRefs us refs).misplaced = []`, then every reference
    resolves to an article with the exact cited key. -/
theorem all_refs_resolved_of_nil (us : List Unit) (refs : List Ref)
    (h : (scanRefs us refs).misplaced = []) :
    ∀ r ∈ refs, ∃ u, us[r.pos]? = some u ∧ u.key = r.citedKey := by
  intro r hr
  apply resolved_of_not_misplaced us refs r hr
  simp [h]

theorem scanDupsGo_acc_subset (f : String → Option Nat) (k : Nat) (us : List Unit)
    (acc dups : List (Nat × Nat))
    (h : scanDupsGo f k us acc = some dups) :
    ∀ x ∈ acc, x ∈ dups := by
  induction us generalizing k acc with
  | nil =>
    simp [scanDupsGo] at h
    subst h
    intro x hx
    exact List.mem_reverse.mpr hx
  | cons u us ih =>
    simp only [scanDupsGo] at h
    cases hf : f u.key with
    | none => simp [hf] at h
    | some j =>
      simp only [hf] at h
      split at h
      · exact ih (k + 1) acc h
      · split at h
        · intro x hx
          exact ih (k + 1) ((k, j) :: acc) h x (List.mem_cons_of_mem _ hx)
        · simp at h

theorem scanDupsGo_spec (f : String → Option Nat) (k : Nat) (us : List Unit)
    (acc dups : List (Nat × Nat))
    (h : scanDupsGo f k us acc = some dups) :
    ∀ (idx : Nat) (u : Unit), us[idx]? = some u →
      ∃ j, f u.key = some j ∧ (j = k + idx ∨ (j < k + idx ∧ (k + idx, j) ∈ dups)) := by
  induction us generalizing k acc with
  | nil =>
    intro idx u hget
    simp at hget
  | cons u₀ us ih =>
    simp only [scanDupsGo] at h
    cases hf : f u₀.key with
    | none => simp [hf] at h
    | some j₀ =>
      simp only [hf] at h
      intro idx u hget
      cases idx with
      | zero =>
        simp at hget
        subst hget
        refine ⟨j₀, hf, ?_⟩
        split at h
        · rename_i heq
          left
          simp [beq_iff_eq] at heq
          omega
        · split at h
          · rename_i hlt
            right
            refine ⟨by omega, ?_⟩
            have hmem := scanDupsGo_acc_subset f (k + 1) us ((k, j₀) :: acc) dups h (k, j₀) (by simp)
            simpa using hmem
          · simp at h
      | succ n =>
        simp at hget
        have hstep : ∀ acc', scanDupsGo f (k + 1) us acc' = some dups →
            ∃ j, f u.key = some j ∧ (j = k + (n + 1) ∨ (j < k + (n + 1) ∧ (k + (n + 1), j) ∈ dups)) := by
          intro acc' h'
          obtain ⟨j, hfj, hor⟩ := ih (k + 1) acc' h' n u hget
          refine ⟨j, hfj, ?_⟩
          have heq : k + 1 + n = k + (n + 1) := by omega
          rw [← heq]
          exact hor
        split at h
        · exact hstep acc h
        · split at h
          · exact hstep ((k, j₀) :: acc) h
          · simp at h

/-- **Oracle Absent Soundness**: if `scanDups f us = some dups` and `f key = none`,
    then `key` occurs nowhere in `us`. -/
theorem absent_of_scanDups (f : String → Option Nat) (us : List Unit) (dups : List (Nat × Nat))
    (h : scanDups f us = some dups) (key : String) (hnone : f key = none) :
    ∀ u ∈ us, u.key ≠ key := by
  intro u hmem heq
  obtain ⟨idx, hget⟩ := List.mem_iff_getElem?.mp hmem
  obtain ⟨j, hfj, _⟩ := scanDupsGo_spec f 0 us [] dups h idx u hget
  rw [heq, hnone] at hfj
  cases hfj

/-- **Duplicate Completeness**: if `scanDups f us = some dups`, then for any two distinct
    positions `i₁ < i₂` carrying the same article key, `(i₂, j)` is recorded in `dups`
    for some earlier `j < i₂`. -/
theorem duplicates_complete (f : String → Option Nat) (us : List Unit) (dups : List (Nat × Nat))
    (h : scanDups f us = some dups)
    {i₁ i₂ : Nat} {u₁ u₂ : Unit}
    (hlt : i₁ < i₂)
    (h₁ : us[i₁]? = some u₁) (h₂ : us[i₂]? = some u₂) (hkey : u₁.key = u₂.key) :
    ∃ j < i₂, (i₂, j) ∈ dups := by
  obtain ⟨j₁, hf₁, hor₁⟩ := scanDupsGo_spec f 0 us [] dups h i₁ u₁ h₁
  obtain ⟨j₂, hf₂, hor₂⟩ := scanDupsGo_spec f 0 us [] dups h i₂ u₂ h₂
  rw [← hkey, hf₁] at hf₂
  injection hf₂ with hjeq
  subst hjeq
  have hjle : j₁ ≤ i₁ := by
    rcases hor₁ with rfl | ⟨h', _⟩ <;> omega
  rcases hor₂ with h₂eq | ⟨h₂lt, hmem⟩
  · omega
  · exact ⟨j₁, by omega, by simpa using hmem⟩

/-- **Unique Keys Corollary**: if `scanDups f us = some []`, then all article keys in `us`
    are pairwise distinct. -/
theorem keys_unique_of_scanDups_nil (f : String → Option Nat) (us : List Unit)
    (h : scanDups f us = some [])
    {i₁ i₂ : Nat} {u₁ u₂ : Unit}
    (h₁ : us[i₁]? = some u₁) (h₂ : us[i₂]? = some u₂) (hkey : u₁.key = u₂.key) :
    i₁ = i₂ := by
  by_cases hlt : i₁ < i₂
  · obtain ⟨_, _, hmem⟩ := duplicates_complete f us [] h hlt h₁ h₂ hkey
    cases hmem
  · by_cases hgt : i₂ < i₁
    · obtain ⟨_, _, hmem⟩ := duplicates_complete f us [] h hgt h₂ h₁ hkey.symm
      cases hmem
    · omega

/-- **Duplicate Soundness**: if `isDuplicate ks (later, earlier) = true`, then `earlier < later`
    and both positions exist in `ks` with the exact same key. -/
theorem isDuplicate_sound (ks : List String) (d : Nat × Nat)
    (h : isDuplicate ks d = true) :
    d.2 < d.1 ∧ ∃ k, ks[d.1]? = some k ∧ ks[d.2]? = some k := by
  simp only [isDuplicate, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with ⟨hlt, hmatch⟩
  refine ⟨hlt, ?_⟩
  cases h1 : ks[d.1]? with
  | none => simp [h1] at hmatch
  | some a =>
    cases h2 : ks[d.2]? with
    | none => simp [h1, h2] at hmatch
    | some b =>
      simp [h1, h2, beq_iff_eq] at hmatch
      exact ⟨a, rfl, by rw [hmatch]⟩

end CoLaw
