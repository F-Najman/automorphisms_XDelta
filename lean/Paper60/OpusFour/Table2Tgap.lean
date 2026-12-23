import Paper60.AutomorphismTables
import NormalizerDelta.Table2
import Paper60.OpusFour.Tgap
import Paper60.OpusFour.Table2Row13
import Paper60.OpusFour.Table2Row24
import Paper60.OpusFour.Table2Row2
import Paper60.OpusFour.Table2Row9
import Paper60.OpusFour.Table2Row17

/-! # Modular counts for Table 2 and candidate orders for its index-two rows

`table2_modularAutomorphisms` is the Table 2 analogue of `Paper60.table1_modularAutomorphisms`:
the normalizer index of Table 2 (`NormalizerLean.Table2.indices`) counts the modular
automorphisms of the compact curve.

Rows 13 (level 150, Δ = ⟨−1, 11⟩) and 24 (level 200, Δ = ⟨−1, 9, 11⟩) are unramified double covers
of X₀(150) and X₀(200), of genus 37 (`Table2Row13`, `Table2Row24`). With 240 and 480 modular
automorphisms, `Tgap.card_aut_mem_candidates` leaves the orders `240, 480, 720, 1440`, respectively
`480, 1440`. Rows 2 (level 75), 9 (level 125) and 17 (level 175) are double covers of genus 9, 16
and 29 (`Table2Row2`, `Table2Row9`, `Table2Row17`; row 9 is ramified at the two elliptic points of
`X₀(125)`), with 120, 100 and 120 modular automorphisms; the candidates are `120, 240`,
`100, 200, 300, 600` and `120, 240, 360, 480, 840`. These are lists of possible orders, not full
orders. -/

namespace Paper60.OpusFour

open Analytic NormalizerLean.Table2

private theorem neg_one_mem_row2 (r : Row) : (-1 : (ZMod r.level)ˣ) ∈ r.subgroup := by
  apply (show Subgroup.zpowers (-1 : (ZMod r.level)ˣ) ≤ r.subgroup from
    le_trans le_sup_left le_sup_left)
  exact Subgroup.mem_zpowers _

/-- **All 28 normalizer indices of Table 2 count modular automorphisms** of the compact curves. -/
theorem table2_modularAutomorphisms (i : Fin 28) :
    let r := entries i
    Nat.card {u : Aut (gammaDelta r.level r.subgroup) // IsModular u} = r.normalizerIndex := by
  let r := entries i
  change Nat.card {u : Aut (gammaDelta r.level r.subgroup) // IsModular u} = r.normalizerIndex
  rw [card_modularAut_eq_real_normalizer_relIndex _ _ (neg_one_mem_row2 r),
    gammaDeltaReal_eq_normalizerLean]
  exact (NormalizerLean.Table2.indices i).2.1

/-- Table 2, row 13: `#Aut(X_Δ(150)) ∈ {240, 480, 720, 1440}`. -/
theorem table2_row13_candidates :
    Nat.card (Aut Table2Row13.H) ∈ ([240, 480, 720, 1440] : List ℕ) := by
  have hm : Nat.card {u : Aut Table2Row13.H // IsModular u} = 240 := by
    have h := table2_modularAutomorphisms (13 : Fin 28)
    exact h
  have h := Tgap.card_aut_mem_candidates Table2Row13.H Table2Row13.genus_H (by norm_num) hm
  rwa [show Tgap.candidates 37 240 = [240, 480, 720, 1440] by decide +kernel] at h

/-- Table 2, row 24: `#Aut(X_Δ(200)) ∈ {480, 1440}`. -/
theorem table2_row24_candidates :
    Nat.card (Aut Table2Row24.H) ∈ ([480, 1440] : List ℕ) := by
  have hm : Nat.card {u : Aut Table2Row24.H // IsModular u} = 480 := by
    have h := table2_modularAutomorphisms (24 : Fin 28)
    exact h
  have h := Tgap.card_aut_mem_candidates Table2Row24.H Table2Row24.genus_H (by norm_num) hm
  rwa [show Tgap.candidates 37 480 = [480, 1440] by decide +kernel] at h

/-- Table 2, row 2: `#Aut ∈ [120, 240]`. -/
theorem table2_row2_candidates :
    Nat.card (Aut Table2Row2.H) ∈ ([120, 240] : List ℕ) := by
  have hm : Nat.card {u : Aut Table2Row2.H // IsModular u} = 120 := by
    have h := table2_modularAutomorphisms (2 : Fin 28)
    exact h
  have h := Tgap.card_aut_mem_candidates Table2Row2.H Table2Row2.genus_H (by norm_num) hm
  rwa [show Tgap.candidates 9 120 = [120, 240] by decide +kernel] at h

/-- Table 2, row 9: `#Aut ∈ [100, 200, 300, 600]`. -/
theorem table2_row9_candidates :
    Nat.card (Aut Table2Row9.H) ∈ ([100, 200, 300, 600] : List ℕ) := by
  have hm : Nat.card {u : Aut Table2Row9.H // IsModular u} = 100 := by
    have h := table2_modularAutomorphisms (9 : Fin 28)
    exact h
  have h := Tgap.card_aut_mem_candidates Table2Row9.H Table2Row9.genus_H (by norm_num) hm
  rwa [show Tgap.candidates 16 100 = [100, 200, 300, 600] by decide +kernel] at h

/-- Table 2, row 17: `#Aut ∈ [120, 240, 360, 480, 840]`. -/
theorem table2_row17_candidates :
    Nat.card (Aut Table2Row17.H) ∈ ([120, 240, 360, 480, 840] : List ℕ) := by
  have hm : Nat.card {u : Aut Table2Row17.H // IsModular u} = 120 := by
    have h := table2_modularAutomorphisms (17 : Fin 28)
    exact h
  have h := Tgap.card_aut_mem_candidates Table2Row17.H Table2Row17.genus_H (by norm_num) hm
  rwa [show Tgap.candidates 29 120 = [120, 240, 360, 480, 840] by decide +kernel] at h

end Paper60.OpusFour

#print axioms Paper60.OpusFour.table2_modularAutomorphisms
#print axioms Paper60.OpusFour.table2_row13_candidates
#print axioms Paper60.OpusFour.table2_row24_candidates
#print axioms Paper60.OpusFour.table2_row2_candidates
#print axioms Paper60.OpusFour.table2_row9_candidates
#print axioms Paper60.OpusFour.table2_row17_candidates
