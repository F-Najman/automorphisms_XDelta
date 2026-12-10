import CheckAnalyticGaloisConjugation
import Paper60.Level63LiftComparison
import Theorems.Thm_AlgebraicCurve_SemilinearAut_existsUnique_baseAut_eq_smul_algebraMap_eq_of_constantFieldExtension

set_option autoImplicit false

/-! A geometric automorphism of the arithmetic Fourier field is realized by a
biholomorphism of its compact analytification. -/

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

local notation "XΔ" => Analytic.Curve (gammaDelta N Δ)
local notation "F" => xHFunctionField N Δ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Fc" => laurentBaseChange ℂ F

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- An arithmetic Fourier-field automorphism extends to the complex Fourier field. -/
theorem exists_complexAut_extends (ι : ℚbar →ₐ[ℚ] ℂ) (a : Fa ≃ₐ[ℚbar] Fa) :
    ∃ b : Fc ≃ₐ[ℂ] Fc, ∀ x, complexFourierEmbedding ι F (a x) = b (complexFourierEmbedding ι F x) := by
  let : Algebra ℚbar ℂ := ι.toRingHom.toAlgebra
  let : Algebra ℚbar Fc := ((algebraMap ℂ Fc).comp ι.toRingHom).toAlgebra
  let : Algebra Fa Fc := complexFourierAlgebra ι F
  have : IsScalarTower ℚbar ℂ Fc := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : IsScalarTower ℚbar Fa Fc := IsScalarTower.of_algebraMap_eq fun c ↦ by
    change algebraMap ℂ Fc (ι c) = complexFourierEmbedding ι F (algebraMap ℚbar Fa c)
    apply Subtype.ext
    change algebraMap ℂ (LaurentSeries ℂ) (ι c) =
      coeffMap ι.toRingHom (algebraMap ℚbar (LaurentSeries ℚbar) c)
    rw [algebraMap_laurentSeries_eq_single, algebraMap_laurentSeries_eq_single, coeffMap_single]
    rfl
  let hF := intermediateFourierFieldGenerators N Δ
  obtain ⟨b, ⟨hb, hba⟩, _⟩ :=
    SemilinearAut.existsUnique_baseAut_eq_smul_algebraMap_eq_of_constantFieldExtension
      ℚbar Fa ℂ Fc hF.1 hF.2 (adjoin_range_complexFourierEmbedding ι F)
      (SemilinearAut.ofAlgAut a) (RingEquiv.refl ℂ) (fun _ => rfl)
  let b₀ : Fc ≃ₐ[ℂ] Fc :=
    { SemilinearAut.toRingAut b with
      commutes' := fun c => (SemilinearAut.commutes b c).trans (congrArg (algebraMap ℂ Fc) (hb c)) }
  exact ⟨b₀, fun x => (hba x).symm⟩

/-- Scalar extension of an actual geometric Fourier-field automorphism gives
a biholomorphism with exactly that arithmetic pullback. -/
theorem exists_analyticAutDescends (ι : ℚbar →ₐ[ℚ] ℂ) (a : Fa ≃ₐ[ℚbar] Fa) :
    ∃ u : Analytic.Aut (gammaDelta N Δ), AnalyticAutDescends N Δ ι u a := by
  obtain ⟨b₀, hb₀⟩ := exists_complexAut_extends N Δ ι a
  let e := analyticFourierEquiv N Δ
  let f := e.trans (b₀.trans e.symm)
  let u := Paper60.MeromorphicComparison.comapEquiv.symm f
  refine ⟨u, ?_⟩
  intro x
  change complexFourierEmbedding ι F (a x) = e
    (MeromorphicFunction.comapAlgEquiv u (e.symm (complexFourierEmbedding ι F x)))
  have hu : MeromorphicFunction.comapAlgEquiv u = f :=
    Paper60.MeromorphicComparison.comapEquiv.apply_symm_apply f
  rw [hu]
  change complexFourierEmbedding ι F (a x) = e
    (e.symm (b₀ (e (e.symm (complexFourierEmbedding ι F x)))))
  rw [AlgEquiv.apply_symm_apply, AlgEquiv.apply_symm_apply]
  exact hb₀ x

/-- An arithmetic Fourier pullback determines its analytic realization uniquely. -/
theorem analyticAut_eq_of_common_descent (ι : ℚbar →ₐ[ℚ] ℂ)
    {u v : Analytic.Aut (gammaDelta N Δ)} {a : Fa ≃ₐ[ℚbar] Fa}
    (hu : AnalyticAutDescends N Δ ι u a) (hv : AnalyticAutDescends N Δ ι v a) : u = v := by
  let : Algebra Fa Fc := complexFourierAlgebra ι F
  let S := IntermediateField.adjoin ℂ (Set.range (complexFourierEmbedding ι F))
  have hS : S = ⊤ := adjoin_range_complexFourierEmbedding ι F
  let e := analyticFourierEquiv N Δ
  let U := (analyticAutComplex N Δ u).toAlgHom.comp S.val
  let V := (analyticAutComplex N Δ v).toAlgHom.comp S.val
  have he : U = V := by
    apply IntermediateField.adjoin_algHom_ext ℂ
    rintro _ ⟨x, rfl⟩
    exact (hu x).symm.trans (hv x)
  apply Paper60.MeromorphicComparison.comapEquiv.injective
  change MeromorphicFunction.comapAlgEquiv u = MeromorphicFunction.comapAlgEquiv v
  apply AlgEquiv.ext
  intro x
  apply e.injective
  have hx : e x ∈ S := hS ▸ trivial
  have he' := DFunLike.congr_fun he (⟨e x, hx⟩ : S)
  change e (MeromorphicFunction.comapAlgEquiv u (e.symm (e x))) =
    e (MeromorphicFunction.comapAlgEquiv v (e.symm (e x))) at he'
  simpa only [AlgEquiv.symm_apply_apply] using he'

#print axioms exists_complexAut_extends
#print axioms exists_analyticAutDescends
#print axioms analyticAut_eq_of_common_descent

end
end Paper60.OggPort
