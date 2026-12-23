import L82Cusp192
import L82Apply192

/-! # Lemma 8.2(a) at N = 192 — UNCONDITIONAL (Worker 1, with Worker 2's reduction)

Table 1 entry 41: `Δ = L192.D192 = ⟨−1, 91, 191⟩`, genus 41, `Δ' = (ℤ/192)ˣ` (index 2, deck ⟨7⟩).
Worker 2's frozen `lemma82_192_of_cusp_tests` reduces Lemma 8.2(a) to `CuspTests192`, certified in
`Cusp192.cuspTests192` from a basis of 41 eta quotients. No X₀(192)-specific classification of the
automorphisms was found in the libraries, so only the descent conclusion is stated. -/

set_option autoImplicit false

namespace Paper60.Lemma82.Level192Full

open Paper60.Lemma82 Paper60.Arithmetic Paper60.Forget Paper60.NearHurwitzWork.L192

local notation "Qb" => AlgebraicClosure ℚ

/-- **Row 192**: Lemma 8.2(a)'s conclusion for `X_Δ(192)` over `X₀(192)`. -/
theorem row192 (κ : CyclotomicField 192 ℚ →ₐ[ℚ] Qb) (R : RationalCurve 192 D192 κ)
    (S : RationalCurve 192 ⊤ κ) (ι : Qb →ₐ[ℚ] ℂ) :
    DescentConclusion (le_top : D192 ≤ ⊤) R S ι :=
  lemma82_192_of_cusp_tests Cusp192.cuspTests192 κ R S ι

end Paper60.Lemma82.Level192Full

#print axioms Paper60.Lemma82.Level192Full.row192
