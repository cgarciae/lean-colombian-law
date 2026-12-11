import CoLaw.Basic

/-!
# CoLaw.Mutation — Negative & Mutation Tests for the Structural Verifier

Verifies that `scanRefs`, `scanDups`, and `ByteTrie` genuinely detect every fault class
and cannot silently pass when a statute or index oracle is mutated:
1. Clean baseline passes with zero faults.
2. Deleting a cited article is caught in `misplaced`.
3. Repealing / declaring inexequible a cited article is caught in `repealed`.
4. Repealing a cited numeral is caught in `repealedNums`.
5. Citing a nonexistent numeral is caught in `missingNums`.
6. Duplicating an article key is caught by `scanDups` and verified by `isDuplicate`.
7. A corrupted `ByteTrie` oracle is rejected (`scanDups = none`).
-/

namespace CoLaw.Mutation
open CoLaw

def cleanArticles : List CoLaw.Unit :=
  [ { key := "1", repealed := false, numerales := ["1", "2", "3"], literales := [], incisos := 2 }
  , { key := "2", repealed := false, numerales := ["1", "2"], literales := ["a", "b"], incisos := 3 }
  , { key := "3", repealed := false, numerales := [], literales := [], incisos := 1 }
  ]

def cleanRefs : List CoLaw.Ref :=
  [ { pos := 0, site := "ley-test/art_1_2", citedKey := "1", citedNumerales := ["2"] }
  , { pos := 1, site := "ley-test/art_2_3", citedKey := "2", citedNumerales := ["1"] }
  ]

def cleanTrie : ByteTrie :=
  ByteTrie.node none
    [ (49, ByteTrie.node (some 0) []) -- "1" -> 0
    , (50, ByteTrie.node (some 1) []) -- "2" -> 1
    , (51, ByteTrie.node (some 2) []) -- "3" -> 2
    ]

/-- 1. Clean baseline has zero citation faults and zero duplicate keys. -/
theorem baseline_is_clean :
    scanRefs cleanArticles cleanRefs = { misplaced := [], repealed := [], repealedNums := [], missingNums := [] } ∧
    scanDups cleanTrie.lookup cleanArticles = some [] := by
  decide +kernel

/-- 2. Deleting target article `"1"` causes the citation to be caught in `misplaced`. -/
theorem mutation_deleted_article_caught :
    let mutated := cleanArticles.tail
    (scanRefs mutated cleanRefs).misplaced = [("ley-test/art_1_2", "1"), ("ley-test/art_2_3", "2")] := by
  decide +kernel

/-- 3. Marking article `"1"` repealed (*Derogado* / *Inexequible*) is caught in `repealed`. -/
theorem mutation_repealed_article_caught :
    let mutated :=
      [ { key := "1", repealed := true, numerales := ["1", "2", "3"], literales := [], incisos := 0 }
      , { key := "2", repealed := false, numerales := ["1", "2"], literales := ["a", "b"], incisos := 3 }
      , { key := "3", repealed := false, numerales := [], literales := [], incisos := 1 }
      ]
    (scanRefs mutated cleanRefs).repealed = [("ley-test/art_1_2", "1")] := by
  decide +kernel

/-- 4. Marking numeral `"2"` of article `"1"` repealed is caught in `repealedNums`. -/
theorem mutation_repealed_numeral_caught :
    let mutated :=
      [ { key := "1", repealed := false, numerales := ["1", "3"], repealedNumerales := ["2"], literales := [], incisos := 2 }
      , { key := "2", repealed := false, numerales := ["1", "2"], literales := ["a", "b"], incisos := 3 }
      ]
    (scanRefs mutated cleanRefs).repealedNums = [("ley-test/art_1_2", "1", "2")] := by
  decide +kernel

/-- 5. Citing a nonexistent numeral `"9"` of article `"1"` is caught in `missingNums`. -/
theorem mutation_missing_numeral_caught :
    let badRefs := [ { pos := 0, site := "ley-test/art_1_2", citedKey := "1", citedNumerales := ["9"] } ]
    (scanRefs cleanArticles badRefs).missingNums = [("ley-test/art_1_2", "1", "9")] := by
  decide +kernel

/-- 6. Duplicating article key `"2"` at position 3 is caught by `scanDups` and certified by `isDuplicate`. -/
theorem mutation_duplicate_key_caught :
    let dupArticles := cleanArticles ++ [{ key := "2", repealed := false, numerales := [], literales := [], incisos := 1 }]
    scanDups cleanTrie.lookup dupArticles = some [(3, 1)] ∧
    isDuplicate (dupArticles.map (·.key)) (3, 1) = true := by
  decide +kernel

/-- 7. A corrupted `ByteTrie` pointing `"1"` to a later index (2) is rejected with `none`. -/
theorem mutation_corrupted_trie_rejected :
    let badTrie : ByteTrie :=
      ByteTrie.node none
        [ (49, ByteTrie.node (some 2) [])
        , (50, ByteTrie.node (some 1) [])
        , (51, ByteTrie.node (some 2) [])
        ]
    scanDups badTrie.lookup cleanArticles = none := by
  decide +kernel

end CoLaw.Mutation
