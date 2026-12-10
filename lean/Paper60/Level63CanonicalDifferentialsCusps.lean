import Paper60.Level63CanonicalDifferentials
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Pullback
import TauCeti.Analysis.Complex.UpperHalfPlane.SmulDeriv
import TauCeti.Analysis.Complex.Periodic
import Mathlib.NumberTheory.ModularForms.QExpansion

/-! # Weight-two cusp differentials in the interior and at a cusp

On the upper half-plane a weight-two form is the coefficient of an invariant
holomorphic differential. At a cusp its coefficient in the parameter
`q = exp(2πiτ/h)` extends through zero because its Fourier constant term vanishes. -/

namespace Paper60.Level63.CanonicalDifferentials

open TauCeti.RiemannSurface UpperHalfPlane Filter Complex Function
open scoped Manifold UpperHalfPlane ModularForm MatrixGroups Topology Real

noncomputable section

abbrev S₂ := CuspForm (gammaDelta 63 delta63) 2

/-- The pullback expression `f(τ) dτ` on the upper half-plane. -/
def upperDifferential (f : ℍ → ℂ) : OneForm ℍ :=
  f • mvfderiv 𝓘(ℂ) ((↑) : ℍ → ℂ)

theorem upperDifferential_coeff (f : ℍ → ℂ) (τ : ℍ) :
    (upperDifferential f).coeff (chartAt ℂ τ) τ = f τ := by
  apply (OneForm.coeff_eq_iff _ (IsManifold.chart_mem_maximalAtlas τ) (mem_chart_source ℂ τ)).mpr
  rfl

theorem upperDifferential_holomorphic {f : ℍ → ℂ} (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f)
    (τ : ℍ) : (upperDifferential f).HolomorphicAt τ := by
  rw [OneForm.holomorphicAt_def, upperDifferential, OneForm.coeff_smul]
  exact (TauCeti.analyticAt_comp_chartAt_symm (Eventually.of_forall hf)).mul
    (OneForm.holomorphicAt_mvfderiv (Eventually.of_forall UpperHalfPlane.mdifferentiable_coe))

/-- Weight two cancels the Jacobian of each Möbius transformation. -/
theorem upperDifferential_invariant (f : S₂) (g : SL(2, ℤ))
    (hg : g ∈ gammaDelta 63 delta63) :
    (upperDifferential f).pullback (fun z : ℍ ↦ g • z) = upperDifferential f := by
  funext τ
  let e := chartAt ℂ τ
  have he := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℂ)) (n := 1) τ
  have ht := mem_chart_source ℂ τ
  have hdet : (g : GL (Fin 2) ℝ).val.det = 1 :=
    ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) g).property
  apply ((OneForm.coeff_eq_iff _ he ht).mp rfl).symm.trans
  rw [OneForm.coeff_pullback _ he (IsManifold.chart_mem_maximalAtlas (g • τ)) ht
    (mem_chart_source ℂ (g • τ)) (UpperHalfPlane.mdifferentiable_smul (g := (g : GL (Fin 2) ℝ)) (by simp) τ)]
  change ((upperDifferential f).coeff (chartAt ℂ (g • τ)) ((g • τ : ℍ) : ℂ) *
    deriv ((fun z : ℍ ↦ ((g • z : ℍ) : ℂ)) ∘ e.symm) τ) • mvfderiv 𝓘(ℂ) e τ = _
  rw [upperDifferential_coeff,
    (TauCeti.UpperHalfPlane.comp_chartAt_symm_eventuallyEq
      (fun z : ℍ ↦ ((g • z : ℍ) : ℂ)) τ).deriv_eq]
  change (f (g • τ) * deriv (fun w : ℂ ↦ (((g : GL (Fin 2) ℝ) • ofComplex w : ℍ) : ℂ)) τ) • _ = _
  rw [UpperHalfPlane.deriv_smul (g := (g : GL (Fin 2) ℝ)) (hdet ▸ zero_lt_one),
    SlashInvariantForm.slash_action_eqn_SL'' f hg τ]
  have hn := UpperHalfPlane.denom_ne_zero (g : GL (Fin 2) ℝ) τ
  rw [hdet]
  change ((UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ ^ (2 : ℤ) * f τ) *
    ((1 : ℝ) / UpperHalfPlane.denom (g : GL (Fin 2) ℝ) τ ^ 2)) •
      mvfderiv 𝓘(ℂ) ((↑) : ℍ → ℂ) τ = f τ • mvfderiv 𝓘(ℂ) ((↑) : ℍ → ℂ) τ
  congr 1
  push_cast
  field_simp [hn]
 
/-- The map from the actual level-63 cusp forms to holomorphic differentials on ℍ. -/
def upperCuspLinear : S₂ →ₗ[ℂ] holomorphicOneForms ℍ where
  toFun f := ⟨upperDifferential f, mem_holomorphicOneForms.mpr
    (upperDifferential_holomorphic (ModularFormClass.holo f))⟩
  map_add' f g := by
    apply Subtype.ext
    funext τ
    exact add_smul (f τ) (g τ) (mvfderiv 𝓘(ℂ) ((↑) : ℍ → ℂ) τ)
  map_smul' c f := by
    apply Subtype.ext
    funext τ
    exact mul_smul c (f τ) (mvfderiv 𝓘(ℂ) ((↑) : ℍ → ℂ) τ)

theorem upperCuspLinear_injective : Injective upperCuspLinear := by
  intro f g h
  ext τ
  exact (upperDifferential_coeff f τ).symm.trans
    ((congrArg (fun ω : holomorphicOneForms ℍ ↦ ω.val.coeff (chartAt ℂ τ) τ) h).trans
      (upperDifferential_coeff g τ))

/-- The coefficient of `f dτ` in the width-`h` parameter, with its removable value at zero. -/
def qDifferential (h : ℝ) (f : ℍ → ℂ) (q : ℂ) : ℂ :=
  (h / (2 * Real.pi * Complex.I)) * dslope (cuspFunction h f) 0 q

theorem analyticAt_qDifferential {Γ : Subgroup (GL (Fin 2) ℝ)} (f : CuspForm Γ 2)
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) :
    AnalyticAt ℂ (qDifferential h f) 0 :=
  analyticAt_const.mul ((ModularFormClass.analyticAt_cuspFunction_zero f hh hΓ).dslope 0)

/-- Pulling the regular coefficient back by the actual exponential parameter recovers
the initial weight-two form. This applies to every translated cusp form as well. -/
theorem qDifferential_pullback {Γ : Subgroup (GL (Fin 2) ℝ)} (f : CuspForm Γ 2)
    {h : ℝ} (hh : 0 < h) (hΓ : h ∈ Γ.strictPeriods) (τ : ℍ) :
    qDifferential h f (Periodic.qParam h τ) * deriv (Periodic.qParam h) τ = f τ := by
  have hq := sub_smul_dslope (cuspFunction h f) 0 (Periodic.qParam h τ)
  rw [sub_zero, CuspFormClass.cuspFunction_apply_zero f hh hΓ, sub_zero, smul_eq_mul,
    SlashInvariantFormClass.eq_cuspFunction f τ hΓ hh.ne'] at hq
  rw [qDifferential, TauCeti.Periodic.deriv_qParam]
  rw [← hq]
  have hh' : (h : ℂ) ≠ 0 := ofReal_ne_zero.mpr hh.ne'
  have hπ : (Real.pi : ℂ) ≠ 0 := ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end
end Paper60.Level63.CanonicalDifferentials
