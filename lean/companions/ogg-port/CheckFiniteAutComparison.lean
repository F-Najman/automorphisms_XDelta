import CheckFourierClassification

/-! A positive certified order for the full compact automorphism group
already implies the finiteness needed to descend Laurent coefficients. -/

set_option autoImplicit false
namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke TauCeti.RiemannSurface
noncomputable section

local notation "Qb" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (ι : Qb →ₐ[ℚ] ℂ)
local notation "Xa" => xHFunctionFieldBar N Δ
local notation "Xc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "U" => Analytic.Aut (gammaDelta N Δ)

theorem finite_complexAut_of_finite [Finite U] : Finite (Xc ≃ₐ[ℂ] Xc) := by
  have : CompactSpace (Analytic.Curve (gammaDelta N Δ)) :=
    (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let e := analyticFourierEquiv N Δ
  let f : (Xc ≃ₐ[ℂ] Xc) → U := fun b =>
    MeromorphicComparison.comapEquiv.symm (e.trans (b.trans e.symm))
  apply Finite.of_injective f
  intro a b hab
  have he : e.trans (a.trans e.symm) = e.trans (b.trans e.symm) :=
    MeromorphicComparison.comapEquiv.symm.injective hab
  apply AlgEquiv.ext
  intro x
  obtain ⟨z, rfl⟩ := e.surjective x
  exact e.symm.injective (DFunLike.congr_fun he z)

/-- The total and modular counts transfer together. This version accepts
any positive full analytic count, without a separate genus computation. -/
theorem fourier_counts_of_positive {m : ℕ} (hm : 0 < m) (hc : Nat.card U = m) :
    Nat.card (Xa ≃ₐ[Qb] Xa) = m ∧
      Nat.card {a : Xa ≃ₐ[Qb] Xa // IsFourierModular N Δ ι a} =
        Nat.card {u : U // Analytic.IsModular u} := by
  have : Finite U := Nat.finite_of_card_ne_zero (hc.symm ▸ hm.ne')
  have : Finite (Xc ≃ₐ[ℂ] Xc) := finite_complexAut_of_finite N Δ
  let f : (Xa ≃ₐ[Qb] Xa) → U := fun a => (exists_analyticAutDescends N Δ ι a⁻¹).choose
  have hf (a) : AnalyticAutDescends N Δ ι (f a) a⁻¹ :=
    (exists_analyticAutDescends N Δ ι a⁻¹).choose_spec
  have hi : Function.Injective f := by
    intro a b hab
    apply inv_injective
    exact arithmeticAut_eq_of_common_descent N Δ ι (hf a) (hab.symm ▸ hf b)
  have hs : Function.Surjective f := by
    intro u
    obtain ⟨a, ha⟩ := exists_arithmeticAut_of_complex ι (xHFunctionField N Δ) (analyticAutComplex N Δ u)
    refine ⟨a⁻¹, analyticAut_eq_of_common_descent N Δ ι (hf _) ?_⟩
    rw [inv_inv]
    exact ha
  let e := Equiv.ofBijective f ⟨hi, hs⟩
  refine ⟨(Nat.card_congr e).trans hc, Nat.card_congr (e.subtypeEquiv ?_)⟩
  intro a
  change IsFourierModular N Δ ι a ↔ Analytic.IsModular (f a)
  constructor
  · rintro ⟨u, h, hmod⟩
    rwa [analyticAut_eq_of_common_descent N Δ ι (hf a) h]
  · exact fun h => ⟨f a, hf a, h⟩

#print axioms finite_complexAut_of_finite
#print axioms fourier_counts_of_positive

end
end Paper60.OggPort
