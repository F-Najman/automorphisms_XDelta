import L82Level40Norm

/-! # Lemma 8.2(a) for X_Δ(40), Δ = ⟨−1, 39, 21⟩, the paper's Δ' = (ℤ/40)ˣ (Worker 2)

**CONDITIONAL on `CuspTests40`** (Hecke identities at 41 on S₂(Γ_Δ(40)), Magma-computed, not
formalized). The deck group is cyclic of order 4; the route goes through the deck norm
(`L82BridgeNorm.crossVanishes_of_normPowerSeparates`), since `PowerSeparates 40 Δ ⟨7⟩` is false.
Genus X₀(40) = 3 is proved here (`genus_X0_40`). Modularity of all automorphisms of X₀(40) (needed
for the last clause of `DescentConclusion` to conclude on X_Δ(40)) is not used here. -/

set_option autoImplicit false

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget ModularCurve AlgebraicCurve Paper60.NearHurwitzWork.L40a

local notation "Qb" => AlgebraicClosure ℚ

/-- **`X₀(40)` has genus 3.** -/
theorem genus_X0_40 : Analytic.genus (gammaDelta 40 ⊤) = 3 := by
  apply Paper60.X0Batch.genus_of_checks 40 3 72 0 0 8 gamma0_index
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

theorem d7_40_not_mem : d7_40 ∉ D40a := fun h ↦ by
  have := mem_D40a_iff.mp h
  revert this
  decide +kernel

theorem D40a_lt_top : D40a < ⊤ :=
  lt_top_iff_ne_top.mpr fun h ↦ d7_40_not_mem (h ▸ Subgroup.mem_top _)

/-- **Lemma 8.2(a) hypothesis at 40, Δ' = (ℤ/40)ˣ (CONDITIONAL on `CuspTests40`).** -/
theorem crossVanishes_40_top_of_cusp_tests (ht : CuspTests40)
    (κ : CyclotomicField 40 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 40 D40a κ) : CrossVanishes R ⊤ :=
  crossVanishes_of_normPowerSeparates R (normPowerSeparates_40_of_cusp_tests ht)

/-- **Lemma 8.2 for X_Δ(40), Δ = ⟨−1, 39, 21⟩, Δ' = (ℤ/40)ˣ (CONDITIONAL on `CuspTests40`).** -/
theorem lemma82_40_top_of_cusp_tests (ht : CuspTests40)
    (κ : CyclotomicField 40 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 40 D40a κ) (S : RationalCurve 40 ⊤ κ)
    (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : D40a ≤ ⊤) R S ι :=
  lemma82a D40a_lt_top R S neg_one_mem_D40a ι
    (by rw [Paper60.Specialization.genusFF_eq_analyticGenus, genus_X0_40]; norm_num)
    (crossVanishes_40_top_of_cusp_tests ht κ R)

end Paper60.Lemma82

#print axioms Paper60.Lemma82.genus_X0_40
#print axioms Paper60.Lemma82.crossVanishes_40_top_of_cusp_tests
#print axioms Paper60.Lemma82.lemma82_40_top_of_cusp_tests
