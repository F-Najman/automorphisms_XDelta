import CheckFourierClassification
import CheckFourierForgetCommutes
import Paper60.ClaudeWork.DescentModular

/-! # Descent along a forgetful map with arbitrary base genus

The pullback of a function on the base has the same Laurent expansion
upstairs. If the analytic action upstairs is arithmetic and descends,
each coefficient of the induced pullback downstairs is algebraic. The
Laurent-series descent lemma then supplies the arithmetic function on the
base. This includes the genus zero and one targets in Corollary 1.2.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open ModularCurve Paper60.OggHecke TauCeti.RiemannSurface
open MeromorphicFunction ClaudeWork.DescentModular
open scoped UpperHalfPlane

noncomputable section
local notation "Qb" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[Qb] Fa n d)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  (ι : Qb →ₐ[ℚ] ℂ) (h : Δ ≤ Δ')
  (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
  (a : Ga N Δ) (v : Analytic.Aut (gammaDelta N Δ'))

private theorem base_expansion
    (hl : ∀ x, forget h (fourierAutEquiv N Δ ι hg a x) = v (forget h x))
    (f : Fa N Δ') :
    (analyticAutComplex N Δ' v (complexFourierEmbedding ι _ f) : LaurentSeries ℂ) =
      coeffMap ι.toRingHom (a⁻¹ (fourierForget N h f) : LaurentSeries Qb) := by
  let g := comapAlgEquiv v (fourierMeromorphic N Δ' ι f)
  have he : fourierMeromorphic N Δ ι (a⁻¹ (fourierForget N h f)) =
      comapₐ (forget h) (forget h).holomorphic (forget h).nonconstant g := by
    rw [fourierMeromorphic_inv N Δ ι hg, fourierMeromorphic_forget N ι h (forget h)
      (forget_ofQuotient h)]
    apply MeromorphicFunction.ext
    intro x
    exact congrArg (fourierMeromorphic N Δ' ι f) (hl x)
  change analyticQExpansion N Δ' g = _
  rw [← fourierMeromorphic_qExpansion N Δ ι, he, analyticQExpansion_apply,
    analyticQExpansion_apply]
  rfl

private theorem restrict_inverse
    (hl : ∀ x, forget h (fourierAutEquiv N Δ ι hg a x) = v (forget h x))
    (f : Fa N Δ') : ∃ g : Fa N Δ', fourierForget N h g = a⁻¹ (fourierForget N h f) := by
  have he := base_expansion ι h hg a v hl f
  obtain ⟨g, hg'⟩ := exists_preimage_complexFourierEmbedding ι (xHFunctionField N Δ')
    (analyticAutComplex N Δ' v (complexFourierEmbedding ι _ f)) (fun i => by
      rw [he, coeffMap_coeff]
      exact ⟨_, rfl⟩)
  refine ⟨g, (complexFourierEmbedding ι (xHFunctionField N Δ)).injective ?_⟩
  apply Subtype.ext
  change coeffMap ι.toRingHom (fourierForget N h g : LaurentSeries Qb) = _
  rw [fourierForget_coe]
  exact (congrArg (fun z : laurentBaseChange ℂ (xHFunctionField N Δ') => (z : LaurentSeries ℂ)) hg').trans he

/-- An arithmetic automorphism upstairs inducing a modular analytic
automorphism downstairs restricts to a unique automorphism of the base
field, modular for the same embedding. -/
theorem fourier_descent_of_lift
    (hv : Analytic.IsModular v)
    (hl : ∀ x, forget h (fourierAutEquiv N Δ ι hg a x) = v (forget h x)) :
    ∃! b : Ga N Δ', IsFourierModular N Δ' ι b ∧
      ∀ f : Fa N Δ', a (fourierForget N h f) = fourierForget N h (b f) := by
  have hi : ∀ x, forget h (fourierAutEquiv N Δ ι hg a⁻¹ x) = v⁻¹ (forget h x) := by
    intro x
    rw [map_inv]
    apply (show Function.Injective v from v.injective)
    rw [← hl]
    simp
  choose r hr using restrict_inverse ι h hg a v hl
  have hj := restrict_inverse ι h hg a⁻¹ v⁻¹ hi
  rw [inv_inv] at hj
  choose s hs using hj
  have inj : Function.Injective (fourierForget N h) := (fourierForget N h).injective
  let b : Ga N Δ' := {
    toFun := s
    invFun := r
    left_inv x := inj (by rw [hr, hs]; exact a.symm_apply_apply _)
    right_inv x := inj (by rw [hs, hr]; exact a.apply_symm_apply _)
    map_add' x y := inj (by rw [hs, map_add, map_add, map_add, hs, hs])
    map_mul' x y := inj (by rw [hs, map_mul, map_mul, map_mul, hs, hs])
    commutes' c := inj (by rw [hs, AlgHom.commutes, a.commutes]) }
  refine ⟨b, ⟨⟨v, ?_, hv⟩, fun f => (hs f).symm⟩, ?_⟩
  · intro f
    apply Subtype.ext
    change coeffMap ι.toRingHom (r f : LaurentSeries Qb) =
      (analyticAutComplex N Δ' v (complexFourierEmbedding ι _ f) : LaurentSeries ℂ)
    rw [base_expansion ι h hg a v hl, ← hr, fourierForget_coe]
  · intro c hc
    apply AlgEquiv.ext
    intro f
    exact inj ((hc.2 f).symm.trans (hs f).symm)

#print axioms fourier_descent_of_lift
end
end Paper60.OggPort
