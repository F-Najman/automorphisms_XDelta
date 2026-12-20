import Paper60.OpusBases.T1R3.Classification
import Paper60.OpusBases.T1R4.Classification
import Paper60.OpusBases.T1R5.Classification
import Paper60.OpusBases.T1R6.Classification
import Paper60.OpusBases.T1R7.Classification
import Paper60.OpusBases.T1R9.Classification
import Paper60.OpusBases.T1R12.Classification
import Paper60.OpusBases.T1R27.Classification
import Paper60.OpusBases.X60.Classification
import Paper60.OpusBases.X42.Row18
import Paper60.OpusBases.X56.Row28
import CheckOpusFourHecke
import CheckTable1Row19
import Check69
import Check120
import Grid96Orders
import Paper60.OpusBases.Curve40
import CheckFiniteAutComparison
import CheckFourierLevel63
import CheckRow16
import CheckRows48
import CheckRows72
import Paper60.Row45.Classification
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

/-! Table 1. Transfer the full orders of all forty-two rows to the
Fourier fields, keeping the modular and total counts separate. -/

set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace Paper60

/-- At level 40 the base theorem and the Frobenius argument together
settle the genus-seven double cover, Table 1 at index 15. -/
theorem table1_row15_genus_full_aut :
    let r := NormalizerLean.Table1.entries (15 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 7 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  table1_row15_genus_full_aut_of_base OpusBases.Level40.X0_40_all_modular

#print axioms table1_row15_genus_full_aut

/-- The level-42 base and centrality of the deck involution settle index 18. -/
theorem table1_row18_genus_full_aut :
    let r := NormalizerLean.Table1.entries (18 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 9 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 16 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  OpusBases.X42.table1_row18_of_commute table1_row18_central

#print axioms table1_row18_genus_full_aut

/-- The level-56 base and centrality of the deck involution settle index 28. -/
theorem table1_row28_genus_full_aut :
    let r := NormalizerLean.Table1.entries (28 : Fin 42)
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 9 ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 32 ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a :=
  OpusBases.X56.table1_row28_of_commute table1_row28_central

#print axioms table1_row28_genus_full_aut

end Paper60

namespace Paper60.OggPort.TableOne

open ModularCurve NormalizerLean.Table1

def provedRows : Finset (Fin 42) := {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41}

theorem card_provedRows : provedRows.card = 42 := by decide +kernel

def fullOrder (i : Fin 42) : ℕ :=
  if i = 14 ∨ i = 30 then 2 * (entries i).modularCount else (entries i).modularCount

private theorem subgroup14 : (entries 14).subgroup = delta37 := by
  let u := ZMod.unitOfCoprime 1 (by decide : Nat.Coprime 1 37)
  have hu : u = 1 := by decide +revert
  let v := ZMod.unitOfCoprime 8 (by decide : Nat.Coprime 8 37)
  have hv : v = unitEight37 := Units.ext (by decide +revert)
  change (Subgroup.zpowers (-1) ⊔
    Subgroup.zpowers v ⊔ Subgroup.zpowers u ⊔ Subgroup.zpowers u) = delta37
  rw [hu, hv, Subgroup.zpowers_one_eq_bot, sup_bot_eq, sup_bot_eq,
    sup_eq_right.mpr (show Subgroup.zpowers (-1) ≤ Subgroup.zpowers unitEight37 from
      Subgroup.zpowers_le.mpr neg_one_mem_delta37)]
  rfl

private theorem analytic14 :
    Nat.card (Analytic.Aut (gammaDelta (entries 14).level (entries 14).subgroup)) = 12 := by
  change Nat.card (Analytic.Aut (gammaDelta 37 (entries 14).subgroup)) = _
  rw [subgroup14]
  exact card_delta37_aut

private theorem subgroup30 : (entries 30).subgroup = delta63 := by
  let u := ZMod.unitOfCoprime 1 (by decide : Nat.Coprime 1 63)
  have hu : u = 1 := by decide +revert
  change (Subgroup.zpowers (-1) ⊔
    Subgroup.zpowers Paper60.TableOne.unit59 ⊔ Subgroup.zpowers Paper60.TableOne.unit37 ⊔
    Subgroup.zpowers u) = delta63
  rw [hu, ← Paper60.TableOne.delta63_eq_table1]

private theorem analytic30 :
    Nat.card (Analytic.Aut (gammaDelta (entries 30).level (entries 30).subgroup)) = 96 := by
  change Nat.card (Analytic.Aut (gammaDelta 63 (entries 30).subgroup)) = _
  rw [subgroup30]
  exact Level63.card_coverAut_eq_96

theorem analytic_orders (i : Fin 42) (hi : i ∈ provedRows) :
    Nat.card (Analytic.Aut (gammaDelta (entries i).level (entries i).subgroup)) = fullOrder i := by
  simp only [provedRows, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl
  · exact table1_row0_full_aut.1
  · exact table1_row1_full_aut.1
  · exact table1_row2_full_aut.1
  · exact OpusBases.T1R3.table1_row3_full_aut.1
  · exact OpusBases.T1R4.table1_row4_full_aut.1
  · exact OpusBases.T1R5.table1_row5_full_aut.1
  · exact OpusBases.T1R6.table1_row6_full_aut.1
  · exact OpusBases.T1R7.table1_row7_full_aut.1
  · exact table1_row8_genus_full_aut.2.1
  · exact OpusBases.T1R9.table1_row9_full_aut.1
  · exact table1_row10_genus_full_aut.2.1
  · exact table1_row11_genus_full_aut.2.1
  · exact OpusBases.T1R12.table1_row12_full_aut.1
  · exact table1_row13_genus_full_aut.2.1
  · exact analytic14
  · exact table1_row15_genus_full_aut.2.1
  · exact table1_row16_genus_full_aut.2.1
  · exact table1_row17_genus_full_aut.2.1
  · exact table1_row18_genus_full_aut.2.1
  · exact OpusFour.table1_row19_full_aut.2.1
  · exact table1_row20_genus_full_aut.2.1
  · exact table1_row21_genus_full_aut.2.1
  · exact table1_row22_genus_full_aut.2.1
  · exact table1_row23_genus_full_aut.2.1
  · exact table1_row24_genus_full_aut.2.1
  · exact table1_row25_genus_full_aut.2.1
  · exact table1_row26_genus_full_aut.2.1
  · exact OpusBases.T1R27.table1_row27_full_aut.1
  · exact table1_row28_genus_full_aut.2.1
  · exact (table1_row29_genus_full_aut_of_base OpusBases.X60.full60.2.2).2.1
  · exact analytic30
  · exact table1_row31_genus_full_aut.2.1
  · exact OpusFour.table1_row32_full_aut.2.1
  · exact table1_row33_genus_full_aut.2.1
  · exact table1_row34_genus_full_aut.2.1
  · exact table1_row35_genus_full_aut.2.1
  · exact NearHurwitzWork.table1_row36_genus_full_aut.2.1
  · exact table1_row37_genus_full_aut.2.1
  · exact table1_row38_genus_full_aut.2.1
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

/-- The nonmodular automorphism criterion of Theorem 1.1 on every
settled Table 1 subgroup, with no external classification assumption. -/
theorem geometric_classification (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (i : Fin 42) (hi : i ∈ provedRows) :
    let r := entries i
    letI : NeZero r.level := ⟨level_ne_zero i⟩
    (∃ a, ¬ IsFourierModular r.level r.subgroup ι a) ↔
      IsExceptionalLevel r.level r.subgroup := by
  intro r
  have : NeZero r.level := ⟨level_ne_zero i⟩
  refine ⟨?_, fun he => (fourier_exceptional _ _ ι he).1⟩
  rintro ⟨a, ha⟩
  by_cases he : i = 14 ∨ i = 30
  · dsimp only [r]
    rcases he with rfl | rfl
    · exact isExceptionalLevel_iff.mpr
        (.inr (.inr (.inr (.inl ⟨rfl, heq_of_eq subgroup14⟩))))
    · exact isExceptionalLevel_iff.mpr
        (.inr (.inr (.inr (.inr ⟨rfl, heq_of_eq subgroup30⟩))))
  obtain ⟨hc, hm⟩ := geometric_orders ι i hi
  have : Finite (xHFunctionFieldBar r.level r.subgroup ≃ₐ[AlgebraicClosure ℚ]
      xHFunctionFieldBar r.level r.subgroup) :=
    Nat.finite_of_card_ne_zero (hc.symm ▸ (positive_order i).ne')
  have hlt := Finite.card_subtype_lt ha
  rw [hm, hc, fullOrder, ite_eq_right he] at hlt
  exact (lt_irrefl _ hlt).elim

#print axioms geometric_classification
#print axioms card_provedRows
#print axioms analytic_orders
#print axioms geometric_orders
end Paper60.OggPort.TableOne
