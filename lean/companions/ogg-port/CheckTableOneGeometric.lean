import CheckFiniteAutComparison
import CheckFourierLevel63
import CheckRow16
import Paper60.NextCountsWork.Level21
import Paper60.NextCountsWork.Level24A
import Paper60.NextCountsWork.Level24B
import Paper60.Row30.Tower
import Paper60.Row32.Classification
import Paper60.Row33.Classification
import Paper60.Row40.Classification
import Paper60.AutomorphismLiftingWork.Level36
import Paper60.AutomorphismLiftingWork.Level48
import Paper60.AutomorphismLiftingWork.Level49
import Paper60.AutomorphismLiftingWork.Level50
import Paper60.AutomorphismLiftingWork.Level64
import Paper60.AutomorphismLiftingWork.Level72
import Paper60.NearHurwitzWork.Level75
import Paper60.NearHurwitzWork.Row39Full
import Paper60.NearHurwitzWork.Level144
import Paper60.NearHurwitzWork.Level192

/-! Table 1. Transfer the twenty proved full orders to the
Fourier fields, keeping the modular and total counts separate. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60.OggPort.TableOne

open ModularCurve NormalizerLean.Table1

def provedRows : Finset (Fin 42) := {0, 1, 2, 8, 10, 11, 13, 14, 16, 17, 24, 25, 26, 30, 31, 35, 36, 39, 40, 41}

theorem card_provedRows : provedRows.card = 20 := by decide

def fullOrder (i : Fin 42) : ℕ :=
  if i = 14 ∨ i = 30 then 2 * (entries i).modularCount else (entries i).modularCount

private theorem analytic14 :
    Nat.card (Analytic.Aut (gammaDelta (entries 14).level (entries 14).subgroup)) = 12 := by
  let u := ZMod.unitOfCoprime 1 (by decide : Nat.Coprime 1 37)
  have hu : u = 1 := by decide +revert
  let v := ZMod.unitOfCoprime 8 (by decide : Nat.Coprime 8 37)
  have hv : v = unitEight37 := Units.ext (by decide +revert)
  change Nat.card (Analytic.Aut (gammaDelta 37 (Subgroup.zpowers (-1) ⊔
    Subgroup.zpowers v ⊔ Subgroup.zpowers u ⊔ Subgroup.zpowers u))) = 12
  rw [hu, hv, Subgroup.zpowers_one_eq_bot, sup_bot_eq, sup_bot_eq,
    sup_eq_right.mpr (show Subgroup.zpowers (-1) ≤ Subgroup.zpowers unitEight37 from
      Subgroup.zpowers_le.mpr neg_one_mem_delta37)]
  exact card_delta37_aut

private theorem analytic30 :
    Nat.card (Analytic.Aut (gammaDelta (entries 30).level (entries 30).subgroup)) = 96 := by
  let u := ZMod.unitOfCoprime 1 (by decide : Nat.Coprime 1 63)
  have hu : u = 1 := by decide +revert
  change Nat.card (Analytic.Aut (gammaDelta 63 (Subgroup.zpowers (-1) ⊔
    Subgroup.zpowers Paper60.TableOne.unit59 ⊔ Subgroup.zpowers Paper60.TableOne.unit37 ⊔
    Subgroup.zpowers u))) = 96
  rw [hu, ← Paper60.TableOne.delta63_eq_table1]
  exact Level63.card_coverAut_eq_96

theorem analytic_orders (i : Fin 42) (hi : i ∈ provedRows) :
    Nat.card (Analytic.Aut (gammaDelta (entries i).level (entries i).subgroup)) = fullOrder i := by
  simp only [provedRows, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact table1_row0_full_aut.1
  · exact table1_row1_full_aut.1
  · exact table1_row2_full_aut.1
  · exact table1_row8_genus_full_aut.2.1
  · exact table1_row10_genus_full_aut.2.1
  · exact table1_row11_genus_full_aut.2.1
  · exact table1_row13_genus_full_aut.2.1
  · exact analytic14
  · exact table1_row16_genus_full_aut.2.1
  · exact table1_row17_genus_full_aut.2.1
  · exact table1_row24_genus_full_aut.2.1
  · exact table1_row25_genus_full_aut.2.1
  · exact table1_row26_genus_full_aut.2.1
  · exact analytic30
  · exact table1_row31_genus_full_aut.2.1
  · exact table1_row35_genus_full_aut.2.1
  · exact NearHurwitzWork.table1_row36_genus_full_aut.2.1
  · exact NearHurwitzWork.table1_row39_genus_full_aut.2.1
  · exact NearHurwitzWork.table1_row40_genus_full_aut.2.1
  · exact NearHurwitzWork.table1_row41_genus_full_aut.2.1

theorem level_ne_zero (i : Fin 42) : (entries i).level ≠ 0 := by
  revert i
  decide +kernel

theorem positive_order (i : Fin 42) : 0 < fullOrder i := by
  revert i
  decide +kernel

/-- The arithmetic group has the stated order, including twice the modular
order for the two exceptional intermediate curves. -/
theorem geometric_orders (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (i : Fin 42) (hi : i ∈ provedRows) :
    let r := entries i
    letI : NeZero r.level := ⟨level_ne_zero i⟩
    let X := xHFunctionFieldBar r.level r.subgroup
    Nat.card (X ≃ₐ[AlgebraicClosure ℚ] X) = fullOrder i ∧
      Nat.card {a : X ≃ₐ[AlgebraicClosure ℚ] X // IsFourierModular r.level r.subgroup ι a} =
        r.modularCount := by
  have : NeZero (entries i).level := ⟨level_ne_zero i⟩
  have h := fourier_counts_of_positive (entries i).level (entries i).subgroup ι
    (positive_order i) (analytic_orders i hi)
  exact ⟨h.1, h.2.trans (table1_modularAutomorphisms i)⟩

#print axioms card_provedRows
#print axioms analytic_orders
#print axioms geometric_orders
end Paper60.OggPort.TableOne
