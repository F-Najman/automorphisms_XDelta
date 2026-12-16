import Paper60.FullLevel.TableTwo
import Paper60.OpusFour.Table2Tgap

/-! # Status of Table 2

* Eight rows (`FullLevel.TableTwo.provedRows` = 0, 1, 3, 4, 6, 8, 16, 21) have full order equal to
  the normalizer index, all automorphisms modular (`FullLevel.TableTwo.full_orders`).
* Five index-two rows have a proved genus and a candidate list for the full order
  (`Table2Tgap`): rows 2 (genus 9), 9 (16), 13 (37), 17 (29) and 24 (37).
* The remaining 15 rows (`table2_open`) have neither here.

`table2_status` collects these statements. -/

namespace Paper60.OpusFour

open Analytic NormalizerLean.Table2

/-- The rows of Table 2 with a genus and a candidate list from this batch. -/
def table2Candidates : Finset (Fin 28) := {2, 9, 13, 17, 24}

/-- The rows of Table 2 with neither a full order nor a candidate list. -/
def table2Open : Finset (Fin 28) :=
  Finset.univ \ (FullLevel.TableTwo.provedRows ∪ table2Candidates)

theorem table2_open : table2Open = {5, 7, 10, 11, 12, 14, 15, 18, 19, 20, 22, 23, 25, 26, 27} := by
  decide

/-- **The status of Table 2.** -/
theorem table2_status :
    (∀ i ∈ FullLevel.TableTwo.provedRows,
      let r := entries i
      letI : NeZero r.level := ⟨r.level_ne_zero⟩
      2 ≤ Analytic.genus (gammaDelta r.level r.subgroup) ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = r.normalizerIndex ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a) ∧
    (Analytic.genus Table2Row2.H = 9 ∧ Nat.card (Aut Table2Row2.H) ∈ ([120, 240] : List ℕ)) ∧
    (Analytic.genus Table2Row9.H = 16 ∧
      Nat.card (Aut Table2Row9.H) ∈ ([100, 200, 300, 600] : List ℕ)) ∧
    (Analytic.genus Table2Row13.H = 37 ∧
      Nat.card (Aut Table2Row13.H) ∈ ([240, 480, 720, 1440] : List ℕ)) ∧
    (Analytic.genus Table2Row17.H = 29 ∧
      Nat.card (Aut Table2Row17.H) ∈ ([120, 240, 360, 480, 840] : List ℕ)) ∧
    (Analytic.genus Table2Row24.H = 37 ∧ Nat.card (Aut Table2Row24.H) ∈ ([480, 1440] : List ℕ)) :=
  ⟨FullLevel.TableTwo.full_orders, ⟨Table2Row2.genus_H, table2_row2_candidates⟩,
    ⟨Table2Row9.genus_H, table2_row9_candidates⟩, ⟨Table2Row13.genus_H, table2_row13_candidates⟩,
    ⟨Table2Row17.genus_H, table2_row17_candidates⟩, ⟨Table2Row24.genus_H, table2_row24_candidates⟩⟩

end Paper60.OpusFour

#print axioms Paper60.OpusFour.table2_open
#print axioms Paper60.OpusFour.table2_status
