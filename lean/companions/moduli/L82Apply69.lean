import L82Level69
import L82Bridge
import MFLemma82
import CheckSpecializationInjective

/-! # Lemma 8.2(a) for X_Δ(69), Δ = ⟨−1, 44⟩, Δ' = (ℤ/69)ˣ (Worker 2)

`powerSeparates_69` (Frobenius at 11 separates ⟨2⟩ on `V₂(J_Δ(69))`) and Worker 1's bridge
`crossVanishes_of_powerSeparates` give the hypothesis `CrossVanishes R ⊤` of Lemma 8.2(a) for every
marked rational model `R` of X_Δ(69). With genus `X₀(69) = 7 ≥ 2` (`X0Batch.Cover69.base_genus`
transported by `Specialization.genusFF_eq_analyticGenus`), `Forget.lemma82a` gives the descent
conclusion. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget ModularCurve AlgebraicCurve

local notation "Qb" => AlgebraicClosure ℚ

theorem Da69_lt_top : Paper60.X0Batch.Cover69.Da < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ by
    have hm := Subgroup.mem_top Paper60.OpusFour.Row32.d2
    rw [← h] at hm
    exact Paper60.OpusFour.Row32.d2_not_mem_Da hm

theorem Da69_relIndex_top : Paper60.X0Batch.Cover69.Da.relIndex ⊤ = 2 := by
  rw [Subgroup.relIndex_top_right]
  exact Paper60.X0Batch.Cover69.Da_index

theorem genusFF_X0_69 : genusFF Qb (xHFunctionFieldBar 69 ⊤) = 7 := by
  rw [Paper60.Specialization.genusFF_eq_analyticGenus]
  exact Paper60.X0Batch.Cover69.base_genus

/-- **Lemma 8.2(a) hypothesis at level 69.** -/
theorem crossVanishes_69 (κ : CyclotomicField 69 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 69 Paper60.X0Batch.Cover69.Da κ) :
    CrossVanishes R ⊤ :=
  crossVanishes_of_powerSeparates R le_top Paper60.X0Batch.Cover69.neg_one_mem_Da
    Da69_relIndex_top (Subgroup.mem_top _) Paper60.OpusFour.Row32.d2_not_mem_Da powerSeparates_69

/-- **Lemma 8.2 for X_Δ(69), Δ = ⟨−1, 44⟩, Δ' = (ℤ/69)ˣ**: the deck involution is normal in the
geometric automorphism group, every automorphism lies over a unique automorphism of X₀(69), and
modularity descends. -/
theorem lemma82_69 (κ : CyclotomicField 69 ℚ →ₐ[ℚ] Qb)
    (R : RationalCurve 69 Paper60.X0Batch.Cover69.Da κ) (S : RationalCurve 69 ⊤ κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion Da69_lt_top.le R S ι :=
  lemma82a Da69_lt_top R S Paper60.X0Batch.Cover69.neg_one_mem_Da ι
    (by rw [genusFF_X0_69]; norm_num) (crossVanishes_69 κ R)

end Paper60.Lemma82

#print axioms Paper60.Lemma82.Da69_lt_top
#print axioms Paper60.Lemma82.Da69_relIndex_top
#print axioms Paper60.Lemma82.genusFF_X0_69
#print axioms Paper60.Lemma82.crossVanishes_69
#print axioms Paper60.Lemma82.lemma82_69
