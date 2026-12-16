import Paper60.OpusFour.HurwitzRemark
import Paper60.OpusFour.Table1Genera
import Paper60.NextCountsWork.Level21
import Paper60.NextCountsWork.Level24A
import Paper60.NextCountsWork.Level24B
import Paper60.Row30.Tower
import Paper60.Row32.Classification
import Paper60.Row33.Classification
import Paper60.Row40.Classification
import Paper60.Row45.Classification

/-! # Full orders in Table 1

`table1_full`: 18 rows of Table 1 have, on the exact subgroup `NormalizerLean.Table1.entries i`,
the listed genus and exactly the listed number of automorphisms, all modular (`Table1Full`). They
are the ten rows of `hurwitz_remark` and rows 0, 1, 2, 8, 10, 11, 17, 20, collected from the
existing theorems `table1_rowI_(genus_)full_aut` (genus of rows 0, 1, 2 from `Table1Genera`).
Each order equals the modular count of the table (`table1FullRows_modularCount`).

Not included: rows whose full order in this checkout is conditional (the Hecke assemblies of
rows 4, 7, 15, 18, 19, 28, 29, 32, 38 and the deck-normality reductions of rows 5, 6, 9, 27 in
`OpusFour`), the exceptional rows 14 and 30, and rows whose full-order theorems are stated in
other forms. All 42 rows have genus and modular count (`Table1Genera.table1_genus_modular`). -/

namespace Paper60.OpusFour

/-- Table 1 rows with a full order: zero-based index, genus and order. -/
def table1FullRows : List (Fin 42 × ℕ × ℕ) :=
  [(0, 3, 12), (1, 3, 8), (2, 3, 8), (8, 5, 16), (10, 5, 32), (11, 5, 8), (17, 5, 32),
    (20, 5, 48)] ++ hurwitzRows

theorem table1FullRows_rows :
    table1FullRows.map Prod.fst =
      [0, 1, 2, 8, 10, 11, 17, 20, 13, 24, 25, 26, 31, 35, 36, 39, 40, 41] := by
  decide

theorem table1FullRows_modularCount :
    ∀ x ∈ table1FullRows, (NormalizerLean.Table1.entries x.1).modularCount = x.2.2 := by
  decide

/-- **18 rows of Table 1 with genus and full order, all automorphisms modular.** -/
theorem table1_full : ∀ x ∈ table1FullRows, Table1Full x.1 x.2.1 x.2.2 := by
  intro x hx
  rcases List.mem_append.mp hx with hx | hx
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨Table1Genera.genus_row0, table1_row0_full_aut⟩
    · exact ⟨Table1Genera.genus_row1, table1_row1_full_aut⟩
    · exact ⟨Table1Genera.genus_row2, table1_row2_full_aut⟩
    · exact table1_row8_genus_full_aut
    · exact table1_row10_genus_full_aut
    · exact table1_row11_genus_full_aut
    · exact table1_row17_genus_full_aut
    · exact table1_row20_genus_full_aut
  · exact hurwitz_remark x hx

end Paper60.OpusFour

#print axioms Paper60.OpusFour.table1FullRows_rows
#print axioms Paper60.OpusFour.table1FullRows_modularCount
#print axioms Paper60.OpusFour.table1_full
