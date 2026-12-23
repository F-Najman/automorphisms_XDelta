import L82Level192
import L82ApplyGeneric

/-! # Lemma 8.2(a) for X_Δ(192), Δ = ⟨−1, 91, 191⟩, Δ' = (ℤ/192)ˣ (Worker 2)

**Conditional on `CuspTests192`** (the Hecke identities at 5 on S₂(Γ_Δ(192)), computed with Magma
but not formalized). Genus X₀(192) = 21 is proved (`genus_X0_192`). -/

set_option autoImplicit false

namespace Paper60.Lemma82

open Paper60.Arithmetic Paper60.Forget Paper60.NearHurwitzWork.L192

local notation "Qb" => AlgebraicClosure ℚ

/-- **Lemma 8.2(a) hypothesis at level 192, from the Hecke tests at 5.** -/
theorem crossVanishes_192_of_cusp_tests (ht : CuspTests192)
    (κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 192 D192 κ) :
    CrossVanishes R ⊤ :=
  crossVanishes_top_of_powerSeparates neg_one_mem_D192 D192_index d7_192_not_mem
    (powerSeparates_192_of_cusp_tests ht) κ R

/-- **Lemma 8.2 for X_Δ(192), from the Hecke tests at 5.** -/
theorem lemma82_192_of_cusp_tests (ht : CuspTests192)
    (κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 192 D192 κ)
    (S : RationalCurve 192 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : D192 ≤ ⊤) R S ι :=
  lemma82_top_of_powerSeparates neg_one_mem_D192 D192_index d7_192_not_mem
    (powerSeparates_192_of_cusp_tests ht) (by rw [genus_X0_192]; norm_num) κ R S ι

end Paper60.Lemma82

#print axioms Paper60.Lemma82.crossVanishes_192_of_cusp_tests
#print axioms Paper60.Lemma82.lemma82_192_of_cusp_tests
