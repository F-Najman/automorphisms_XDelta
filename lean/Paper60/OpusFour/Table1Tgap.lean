import Paper60.OpusFour.Table1Status
import Paper60.OpusFour.TgapTable
import Paper60.OpusFour.Table1Mask

/-! # Candidate orders for the remaining rows of Table 1

For the nine Table 1 rows 6, 16, 21, 22, 23, 27, 33, 34, 37, `Tgap.card_aut_mem_candidates` with
the genus of `Table1Genera` and the modular count of the table gives a list of possible orders
(`RowI.candidates`). Rows 16, 21, 22, 23, 33 and 34 have full-order theorems in the FLT companion
(`companions/ogg-port`, `CheckRow16`, `CheckRows48`, `CheckRows72`), a separate package not imported
here; rows 6, 27 and 37 have the conditional or refined statements of `NearHurwitzWork`,
`OpusFour.TripleCovers` and `companions/ogg-port/CheckRow96`. These lists do not replace them.

`table1_covered`: every row of Table 1 is in `table1FullRows` (full order, `table1_full`), in the
`TgapTable` rows 4, 7, 15, 18, 19, 28, 29, 32, 38, in the `Table1Mask` rows 3, 5, 9, 12, 14, 30, or in
the nine rows here; so each row has a full order or a candidate list in this batch. -/

namespace Paper60.OpusFour.Table1Tgap

open scoped MatrixGroups

namespace Row6

/-- The subgroup of Table 1, row 6. -/
abbrev Da : Subgroup (ZMod 28)ˣ := (NormalizerLean.Table1.entries 6).subgroup

/-- The curve of Table 1, row 6. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 28 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 6 (level 28, genus 4, 36 modular automorphisms): `#Aut ∈ [36, 72, 108, 144, 252]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([36, 72, 108, 144, 252] : List ℕ) := by
  have hg : Analytic.genus H = 4 := Table1Genera.genus_row6
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 36 := by
    have h := Paper60.table1_modularAutomorphisms (6 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 4 36 = [36, 72, 108, 144, 252] by decide +kernel] at h

end Row6

namespace Row16

/-- The subgroup of Table 1, row 16. -/
abbrev Da : Subgroup (ZMod 40)ˣ := (NormalizerLean.Table1.entries 16).subgroup

/-- The curve of Table 1, row 16. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 40 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 16 (level 40, genus 9, 64 modular automorphisms): `#Aut ∈ [64, 128, 192, 320, 384]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([64, 128, 192, 320, 384] : List ℕ) := by
  have hg : Analytic.genus H = 9 := Table1Genera.genus_row16
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 64 := by
    have h := Paper60.table1_modularAutomorphisms (16 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 9 64 = [64, 128, 192, 320, 384] by decide +kernel] at h

end Row16

namespace Row21

/-- The subgroup of Table 1, row 21. -/
abbrev Da : Subgroup (ZMod 48)ˣ := (NormalizerLean.Table1.entries 21).subgroup

/-- The curve of Table 1, row 21. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 48 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 21 (level 48, genus 7, 32 modular automorphisms): `#Aut ∈ [32, 64, 96, 288]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([32, 64, 96, 288] : List ℕ) := by
  have hg : Analytic.genus H = 7 := Table1Genera.genus_row21
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 32 := by
    have h := Paper60.table1_modularAutomorphisms (21 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 7 32 = [32, 64, 96, 288] by decide +kernel] at h

end Row21

namespace Row22

/-- The subgroup of Table 1, row 22. -/
abbrev Da : Subgroup (ZMod 48)ˣ := (NormalizerLean.Table1.entries 22).subgroup

/-- The curve of Table 1, row 22. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 48 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 22 (level 48, genus 7, 32 modular automorphisms): `#Aut ∈ [32, 64, 96, 288]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([32, 64, 96, 288] : List ℕ) := by
  have hg : Analytic.genus H = 7 := Table1Genera.genus_row22
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 32 := by
    have h := Paper60.table1_modularAutomorphisms (22 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 7 32 = [32, 64, 96, 288] by decide +kernel] at h

end Row22

namespace Row23

/-- The subgroup of Table 1, row 23. -/
abbrev Da : Subgroup (ZMod 48)ˣ := (NormalizerLean.Table1.entries 23).subgroup

/-- The curve of Table 1, row 23. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 48 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 23 (level 48, genus 13, 64 modular automorphisms): `#Aut ∈ [64, 128, 192, 576]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([64, 128, 192, 576] : List ℕ) := by
  have hg : Analytic.genus H = 13 := Table1Genera.genus_row23
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 64 := by
    have h := Paper60.table1_modularAutomorphisms (23 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 13 64 = [64, 128, 192, 576] by decide +kernel] at h

end Row23

namespace Row27

/-- The subgroup of Table 1, row 27. -/
abbrev Da : Subgroup (ZMod 54)ˣ := (NormalizerLean.Table1.entries 27).subgroup

/-- The curve of Table 1, row 27. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 54 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 27 (level 54, genus 10, 108 modular automorphisms): `#Aut ∈ [108, 216, 324, 432, 756]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([108, 216, 324, 432, 756] : List ℕ) := by
  have hg : Analytic.genus H = 10 := Table1Genera.genus_row27
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 108 := by
    have h := Paper60.table1_modularAutomorphisms (27 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 10 108 = [108, 216, 324, 432, 756] by decide +kernel] at h

end Row27

namespace Row33

/-- The subgroup of Table 1, row 33. -/
abbrev Da : Subgroup (ZMod 72)ˣ := (NormalizerLean.Table1.entries 33).subgroup

/-- The curve of Table 1, row 33. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 72 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 33 (level 72, genus 13, 48 modular automorphisms): `#Aut ∈ [48, 96, 144, 192, 240, 288, 432, 480, 576, 1008]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([48, 96, 144, 192, 240, 288, 432, 480, 576, 1008] : List ℕ) := by
  have hg : Analytic.genus H = 13 := Table1Genera.genus_row33
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 48 := by
    have h := Paper60.table1_modularAutomorphisms (33 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 13 48 = [48, 96, 144, 192, 240, 288, 432, 480, 576, 1008] by decide +kernel] at h

end Row33

namespace Row34

/-- The subgroup of Table 1, row 34. -/
abbrev Da : Subgroup (ZMod 72)ˣ := (NormalizerLean.Table1.entries 34).subgroup

/-- The curve of Table 1, row 34. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 72 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 34 (level 72, genus 25, 96 modular automorphisms): `#Aut ∈ [96, 192, 288, 384, 480, 576, 864, 960, 1152, 2016]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([96, 192, 288, 384, 480, 576, 864, 960, 1152, 2016] : List ℕ) := by
  have hg : Analytic.genus H = 25 := Table1Genera.genus_row34
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 96 := by
    have h := Paper60.table1_modularAutomorphisms (34 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 25 96 = [96, 192, 288, 384, 480, 576, 864, 960, 1152, 2016] by decide +kernel] at h

end Row34

namespace Row37

/-- The subgroup of Table 1, row 37. -/
abbrev Da : Subgroup (ZMod 96)ˣ := (NormalizerLean.Table1.entries 37).subgroup

/-- The curve of Table 1, row 37. -/
noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 96 Da

set_option maxHeartbeats 1000000 in
/-- Table 1, row 37 (level 96, genus 17, 128 modular automorphisms): `#Aut ∈ [128, 256, 384, 640, 768]`. -/
theorem candidates : Nat.card (Analytic.Aut H) ∈ ([128, 256, 384, 640, 768] : List ℕ) := by
  have hg : Analytic.genus H = 17 := Table1Genera.genus_row37
  have hm : Nat.card {u : Analytic.Aut H // Analytic.IsModular u} = 128 := by
    have h := Paper60.table1_modularAutomorphisms (37 : Fin 42)
    exact h
  have h := Tgap.card_aut_mem_candidates H hg (by norm_num) hm
  rwa [show Tgap.candidates 17 128 = [128, 256, 384, 640, 768] by decide +kernel] at h

end Row37

/-- **Every row of Table 1 has a full order or a candidate list in this batch.** -/
theorem table1_covered :
    (List.finRange 42).filter (fun i ↦ i ∉ table1FullRows.map Prod.fst ∧
      i ∉ ([4, 7, 15, 18, 19, 28, 29, 32, 38] : List (Fin 42)) ∧
      i ∉ ([3, 5, 9, 12, 14, 30] : List (Fin 42)) ∧
      i ∉ ([6, 16, 21, 22, 23, 27, 33, 34, 37] : List (Fin 42))) = [] := by
  decide

end Paper60.OpusFour.Table1Tgap

#print axioms Paper60.OpusFour.Table1Tgap.Row6.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row16.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row21.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row22.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row23.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row27.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row33.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row34.candidates
#print axioms Paper60.OpusFour.Table1Tgap.Row37.candidates
#print axioms Paper60.OpusFour.Table1Tgap.table1_covered
