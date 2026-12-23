import L82Level75
import L82Bridge
import MFLemma82
import CheckSpecializationInjective
import Paper60.OpusFour.Table2Row2

/-! # Lemma 8.2(a) for X_Δ(75), Δ = ⟨−1, 59⟩, Δ' = ⟨−1, 4, 26⟩ (Worker 2)

**CONDITIONAL on `CuspTests75`** (Hecke identities at 11, Magma-computed, not formalized).
Δ' = ⟨−1, 4, 26⟩ is `OpusFour.Table2Row2.Da` (units ≡ ±1 mod 5); `Δ.relIndex Δ' = 2`;
genus `X_{Δ'}(75) = 9` (`Table2Row2.genus_H`, unconditional). Worker 1's
`crossVanishes_of_powerSeparates` and `Forget.lemma82a` give the descent conclusion.

Modularity of the automorphisms of `X_{Δ'}(75)` (needed for the last clause of `DescentConclusion`
to give modularity on X_Δ(75)) is proved analytically in `OpusBases.T2Row2.table2_row2_full`
(genus 9, exactly 120 automorphisms, all modular, by Tgap + Riemann–Hurwitz + an order-6 elliptic
element, not by the scan); its transfer to `∀ v : CurveAut S, IsModular ι S v` is not done here. -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget ModularCurve AlgebraicCurve Paper60.NearHurwitzWork.L75

local notation "Qb" => AlgebraicClosure ℚ
local notation "Dp" => Paper60.OpusFour.Table2Row2.Da

theorem D75_le_Dp : D75 ≤ Dp := by
  intro u hu
  have key : ∀ x ∈ S75, x ∈ Paper60.OpusFour.Table2Row2.S := by decide
  exact Paper60.OpusFour.Table2Row2.mem_Da_iff.mpr (key _ (mem_D75_iff.mp hu))

theorem d11_75_mem_Dp : d11_75 ∈ Dp :=
  Paper60.OpusFour.Table2Row2.mem_Da_iff.mpr (by decide +kernel)

theorem D75_lt_Dp : D75 < Dp :=
  lt_of_le_of_ne D75_le_Dp fun h ↦ d11_75_not_mem (h ▸ d11_75_mem_Dp)

theorem D75_relIndex_Dp : D75.relIndex Dp = 2 := by
  have h := Subgroup.relIndex_mul_index D75_le_Dp
  rw [Paper60.OpusFour.Table2Row2.Da_index, D75_index] at h
  omega

theorem genusFF_Dp : genusFF Qb (xHFunctionFieldBar 75 Dp) = 9 := by
  rw [Paper60.Specialization.genusFF_eq_analyticGenus]
  exact Paper60.OpusFour.Table2Row2.genus_H

/-- **Lemma 8.2(a) hypothesis at level 75 (CONDITIONAL on `CuspTests75`).** -/
theorem crossVanishes_75_of_cusp_tests (ht : CuspTests75)
    (κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 75 D75 κ) :
    CrossVanishes R Dp :=
  crossVanishes_of_powerSeparates R D75_le_Dp neg_one_mem_D75 D75_relIndex_Dp d11_75_mem_Dp
    d11_75_not_mem (powerSeparates_75_of_cusp_tests ht)

/-- **Lemma 8.2 for X_Δ(75), Δ = ⟨−1, 59⟩, Δ' = ⟨−1, 4, 26⟩ (CONDITIONAL on `CuspTests75`).** -/
theorem lemma82_75_of_cusp_tests (ht : CuspTests75)
    (κ : CyclotomicField 75 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 75 D75 κ) (S : RationalCurve 75 Dp κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion D75_le_Dp R S ι :=
  lemma82a D75_lt_Dp R S neg_one_mem_D75 ι (by rw [genusFF_Dp]; norm_num)
    (crossVanishes_75_of_cusp_tests ht κ R)

end Paper60.Lemma82

#print axioms Paper60.Lemma82.D75_relIndex_Dp
#print axioms Paper60.Lemma82.genusFF_Dp
#print axioms Paper60.Lemma82.crossVanishes_75_of_cusp_tests
#print axioms Paper60.Lemma82.lemma82_75_of_cusp_tests
