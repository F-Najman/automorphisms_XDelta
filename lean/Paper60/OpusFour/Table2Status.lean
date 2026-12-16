import Paper60.FullLevel.TableTwo
import Paper60.OpusFour.Table2Tgap
import Paper60.OpusFour.Table2Degree

/-! # Status of Table 2

* Eight rows (`FullLevel.TableTwo.provedRows` = 0, 1, 3, 4, 6, 8, 16, 21) have full order equal to
  the normalizer index, all automorphisms modular (`FullLevel.TableTwo.full_orders`).
* Two more rows have full order equal to the normalizer index, all automorphisms modular
  (`Table2Degree`): row 5 (`X_Δ(98)`, genus 19, order 336) and row 15 (`X_Δ(162)`, genus 46,
  order 648).
* Ten rows have a proved genus and a candidate list for the full order (`Table2Tgap`,
  `Table2Degree`): rows 2 (genus 9), 9 (16), 13 (37), 14 (73), 17 (29), 18 (85), 19 (57),
  20 (169), 24 (37) and 26 (73).
* The remaining 8 rows (`table2_open`) have neither here; they are ramified over the cusps of
  `X₀(N)` with degree at least three.

`table2_status` collects these statements. -/

namespace Paper60.OpusFour

open Analytic NormalizerLean.Table2

/-- The rows of Table 2 with a full order from this batch. -/
def table2Full : Finset (Fin 28) := {5, 15}

/-- The rows of Table 2 with a genus and a candidate list from this batch. -/
def table2Candidates : Finset (Fin 28) := {2, 9, 13, 14, 17, 18, 19, 20, 24, 26}

/-- The rows of Table 2 with neither a full order nor a candidate list. -/
def table2Open : Finset (Fin 28) :=
  Finset.univ \ (FullLevel.TableTwo.provedRows ∪ table2Full ∪ table2Candidates)

theorem table2_open : table2Open = {7, 10, 11, 12, 22, 23, 25, 27} := by
  decide

/-- Ten of the 28 rows have a full order. -/
theorem card_full : (FullLevel.TableTwo.provedRows ∪ table2Full).card = 10 := by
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
    (Analytic.genus Table2Row24.H = 37 ∧ Nat.card (Aut Table2Row24.H) ∈ ([480, 1440] : List ℕ)) ∧
    (Analytic.genus Table2Row5.H = 19 ∧ Nat.card (Aut Table2Row5.H) = 336 ∧
      ∀ u : Aut Table2Row5.H, IsModular u) ∧
    (Analytic.genus Table2Row15.H = 46 ∧ Nat.card (Aut Table2Row15.H) = 648 ∧
      ∀ u : Aut Table2Row15.H, IsModular u) ∧
    (Analytic.genus Table2Row14.H = 73 ∧
      Nat.card (Aut Table2Row14.H) ∈ ([480, 960, 1440, 2880] : List ℕ)) ∧
    (Analytic.genus Table2Row18.H = 85 ∧
      Nat.card (Aut Table2Row18.H) ∈ ([360, 720, 1080, 1440, 2520] : List ℕ)) ∧
    (Analytic.genus Table2Row19.H = 57 ∧
      Nat.card (Aut Table2Row19.H) ∈ ([240, 480, 720, 960, 1680] : List ℕ)) ∧
    (Analytic.genus Table2Row20.H = 169 ∧
      Nat.card (Aut Table2Row20.H) ∈ ([720, 1440, 2160, 2880, 5040] : List ℕ)) ∧
    (Analytic.genus Table2Row26.H = 73 ∧
      Nat.card (Aut Table2Row26.H) ∈ ([960, 2880] : List ℕ)) :=
  ⟨FullLevel.TableTwo.full_orders, ⟨Table2Row2.genus_H, table2_row2_candidates⟩,
    ⟨Table2Row9.genus_H, table2_row9_candidates⟩, ⟨Table2Row13.genus_H, table2_row13_candidates⟩,
    ⟨Table2Row17.genus_H, table2_row17_candidates⟩, ⟨Table2Row24.genus_H, table2_row24_candidates⟩,
    ⟨Table2Row5.genus_H, table2_row5_full⟩, ⟨Table2Row15.genus_H, table2_row15_full⟩,
    ⟨Table2Row14.genus_H, table2_row14_candidates⟩, ⟨Table2Row18.genus_H, table2_row18_candidates⟩,
    ⟨Table2Row19.genus_H, table2_row19_candidates⟩, ⟨Table2Row20.genus_H, table2_row20_candidates⟩,
    ⟨Table2Row26.genus_H, table2_row26_candidates⟩⟩

end Paper60.OpusFour

#print axioms Paper60.OpusFour.table2_open
#print axioms Paper60.OpusFour.card_full
#print axioms Paper60.OpusFour.table2_status
