import Paper60.Row30.Forms
import Paper60.SectionEight.ThirtyMiddle
import Paper60.Level63CuspRatios

/-! # Weight-two ratios in the meromorphic function field at level 30 -/

namespace Paper60.Row30

open SectionEight.Thirty (Y)
open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open scoped UpperHalfPlane

/-- The ratio of a weight-two cusp form to the first eta quotient on the actual level-30 curve. -/
noncomputable def ratio (f : CuspForm G30 2) :
    MeromorphicFunction Y :=
  Analytic.ratioOnCurve f (etaCuspForm 0) etaCuspForm_ne_zero

@[simp]
theorem ratio_apply_ofQuotient (f : CuspForm G30 2) (τ : ℍ) :
    ratio f (ofQuotient (Quotient.mk _ τ)) =
      ((f τ / etaCuspForm 0 τ : ℂ) : OnePoint ℂ) :=
  Analytic.ratioOnCurve_apply_ofQuotient f _ etaCuspForm_ne_zero τ

@[simp]
theorem ratio_finitePart_ofQuotient (f : CuspForm G30 2) (τ : ℍ) :
    (ratio f).finitePart (ofQuotient (Quotient.mk _ τ)) =
      f τ / etaCuspForm 0 τ :=
  MeromorphicFunction.finitePart_of_eq_coe (ratio_apply_ofQuotient f τ)

private theorem ext_ratioOnInterior
    {F G : MeromorphicFunction Y}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-- Dividing cusp forms by the first eta quotient is an injective linear map
into the meromorphic function field of the actual compact curve. -/
noncomputable def ratioLinear : CuspForm G30 2 →ₗ[ℂ]
    MeromorphicFunction Y where
  toFun := ratio
  map_add' f g := by
    apply ext_ratioOnInterior
    intro τ
    rw [MeromorphicFunction.add_apply_of_eq_coe (ratio_apply_ofQuotient f τ)
      (ratio_apply_ofQuotient g τ), ratio_apply_ofQuotient]
    rw [add_apply, add_div]
  map_smul' c f := by
    apply ext_ratioOnInterior
    intro τ
    rw [Algebra.smul_def]
    simp only [RingHom.id_apply]
    rw [MeromorphicFunction.mul_apply_of_eq_coe
      (congrFun (MeromorphicFunction.coe_algebraMap c) _) (ratio_apply_ofQuotient f τ),
      ratio_apply_ofQuotient]
    simp [mul_div_assoc]

theorem ratioLinear_injective : Function.Injective ratioLinear := by
  intro f g he
  ext τ
  have H := congrArg (fun F : MeromorphicFunction Y =>
    F.finitePart (ofQuotient (Quotient.mk _ τ))) he
  change (ratio f).finitePart _ = (ratio g).finitePart _ at H
  rw [ratio_finitePart_ofQuotient, ratio_finitePart_ofQuotient] at H
  exact (div_left_inj₀ (etaCuspForm_ne_zero τ)).mp H

end Paper60.Row30
