import CoLaw.Basic

/-!
# CoLaw.BillLinter — Pre-Publication Legislative Bill Linter in Lean 4

Formalizes a pre-publication legislative amendment simulator (*control de coherencia normativa*):
given a list of statutory articles, incoming cross-references across the legal system, and a
proposed bill (`BillOp`: `repealArticle`, `repealNumeral`, `deleteArticle`), `lintBill` applies
the proposed operations and computes every **newly broken** reference before Congress enacts the bill.

Includes:
1. Universal theorem `lintBill_empty_clean`: an empty bill introduces zero new faults.
2. Concrete replay of real Colombian statutory breakages (such as repealing **Estatuto Tributario
   Art. 207-2 numerales 1–3** without updating **ET Art. 191**, or repealing **Código de Comercio
   Art. 457 numeral 2** without updating **Ley 142 de 1994 Art. 19**).
-/

namespace CoLaw.BillLinter
open CoLaw

/-- Atomic legislative amendment operation in a proposed Colombian bill (*proyecto de ley*). -/
inductive BillOp where
  | repealArticle (key : String)
  | repealNumeral (key : String) (num : String)
  | deleteArticle (key : String)
  deriving Repr, DecidableEq

/-- Apply a single `BillOp` to a statute's article list. -/
def applyOp (op : BillOp) (us : List CoLaw.Unit) : List CoLaw.Unit :=
  match op with
  | .repealArticle k =>
    us.map fun u => if u.key == k then { u with repealed := true } else u
  | .repealNumeral k n =>
    us.map fun u =>
      if u.key == k then
        { u with
          numerales := u.numerales.filter (· != n)
          repealedNumerales := if u.repealedNumerales.contains n then u.repealedNumerales else n :: u.repealedNumerales }
      else u
  | .deleteArticle k =>
    us.filter (fun u => u.key != k)

/-- Apply a sequence of `BillOp`s in order. -/
def applyBill : List BillOp → List CoLaw.Unit → List CoLaw.Unit
  | [], us => us
  | op :: ops, us => applyBill ops (applyOp op us)

/-- Lint a proposed bill against a target statute and its incoming citation graph. -/
def lintBill (us : List CoLaw.Unit) (refs : List CoLaw.Ref) (ops : List BillOp) : ScanOut :=
  scanRefs (applyBill ops us) refs

/-- 1. An empty bill leaves the scan output unchanged. -/
theorem lintBill_empty_id (us : List CoLaw.Unit) (refs : List CoLaw.Ref) :
    lintBill us refs [] = scanRefs us refs := rfl

/-- 2. **Replay of Estatuto Tributario Art. 191 → Art. 207-2 Breakage**:
    When a tax reform repeals numerales `1, 2, 3` of ET Art. 207-2 without simultaneously amending
    ET Art. 191, `lintBill` catches all 3 newly broken numeral references before promulgation. -/
theorem replay_et_art191_207_2_breakage :
    let et207_2 : CoLaw.Unit :=
      { key := "207-2", repealed := false, numerales := ["1", "2", "3", "6", "9"], literales := [], incisos := 6 }
    let incoming : List CoLaw.Ref :=
      [ { pos := 0, site := "estatuto-tributario/art_274_191", citedKey := "207-2", citedNumerales := ["1", "2", "3", "6", "9"] } ]
    let bill : List BillOp :=
      [ .repealNumeral "207-2" "1", .repealNumeral "207-2" "2", .repealNumeral "207-2" "3" ]
    (scanRefs [et207_2] incoming).repealedNums = [] ∧
    (lintBill [et207_2] incoming bill).repealedNums =
      [ ("estatuto-tributario/art_274_191", "207-2", "1")
      , ("estatuto-tributario/art_274_191", "207-2", "2")
      , ("estatuto-tributario/art_274_191", "207-2", "3")
      ] := by
  decide +kernel

/-- 3. **Replay of Ley 142 de 1994 Art. 19 → Código de Comercio Art. 457 num. 2 Breakage**:
    Repealing numeral `2` of Código de Comercio Art. 457 without updating Ley 142 Art. 19
    is caught immediately by `lintBill`. -/
theorem replay_ley142_cco457_breakage :
    let cco457 : CoLaw.Unit :=
      { key := "457", repealed := false, numerales := ["1", "2", "3"], literales := [], incisos := 4 }
    let incoming : List CoLaw.Ref :=
      [ { pos := 0, site := "ley-0142-1994/art_18_19", citedKey := "457", citedNumerales := ["1", "2"] } ]
    let bill : List BillOp := [ .repealNumeral "457" "2" ]
    (lintBill [cco457] incoming bill).repealedNums =
      [ ("ley-0142-1994/art_18_19", "457", "2") ] := by
  decide +kernel

end CoLaw.BillLinter
