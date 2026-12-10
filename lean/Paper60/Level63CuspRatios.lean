import Paper60.Level63EtaTranslation
import Paper60.CompactCurve
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Extension
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField
import TauCeti.NumberTheory.ModularForms.WeakForm

/-! Equal-weight ratios with a denominator nonvanishing on the upper half-plane
give meromorphic functions on the actual compactified quotient. -/

namespace Paper60.Analytic

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Filter Asymptotics
open Subgroup.CompactifiedQuotient
open Matrix.SpecialLinearGroup
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold

noncomputable section

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex] {k : ℤ}

omit [H.FiniteIndex] in
private theorem ratio_slash (f g : CuspForm (H.map (mapGL ℝ)) k) (s : SL(2, ℤ)) :
    ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s =
      ((f : ℍ → ℂ) ∣[k] s) / ((g : ℍ → ℂ) ∣[k] s) := by
  simpa only [sub_self] using _root_.ModularForm.div_slash_SL2 k k s (f : ℍ → ℂ) (g : ℍ → ℂ)

private theorem weakRatio (f g : CuspForm (H.map (mapGL ℝ)) k) (hg : ∀ τ, g τ ≠ 0) :
    IsWeakForm H 0 ((f : ℍ → ℂ) / (g : ℍ → ℂ)) := by
  have hins : ∀ s ∈ H,
      ((f : ℍ → ℂ) / (g : ℍ → ℂ)) ∣[(0 : ℤ)] s = (f : ℍ → ℂ) / (g : ℍ → ℂ) := by
    intro s hs
    rw [ratio_slash, (ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hs,
      (ModularFormClass.isWeakForm (Γ := H) g).slash_eq _ hs]
  refine TauCeti.isWeakForm_iff_meromorphicAt_cuspFunction.mpr
    ⟨(ModularFormClass.holo f).div (ModularFormClass.holo g) hg, hins, ?_⟩
  intro s
  refine ⟨H.strictLevel, H.strictLevel_pos, TauCeti.periodic_slash_comp_ofComplex hins s, ?_⟩
  rw [ratio_slash]
  exact TauCeti.UpperHalfPlane.meromorphicAt_cuspFunction_div
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := H) f s).meromorphicAt
    (ModularFormClass.analyticAt_cuspFunction_slash (Γ := H) g s).meromorphicAt

private theorem cuspGrowthBound {c w : ℝ} (hw : 0 < w) {f : ℍ → ℂ}
    (h : f =O[atImInfty] fun τ ↦ Real.exp (c * τ.im)) :
    ∃ n : ℤ, f =O[atImInfty] fun τ ↦ Real.exp (2 * Real.pi * n * τ.im / w) := by
  refine ⟨⌈c * w / (2 * Real.pi)⌉, h.trans (isBigO_of_le _ fun τ ↦ ?_)⟩
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.exp_le_exp]
  have hc : c ≤ 2 * Real.pi * ⌈c * w / (2 * Real.pi)⌉ / w := by
    rw [le_div_iff₀ hw, ← div_le_iff₀' (by positivity)]
    exact Int.le_ceil _
  calc c * τ.im ≤ 2 * Real.pi * ⌈c * w / (2 * Real.pi)⌉ / w * τ.im :=
        mul_le_mul_of_nonneg_right hc τ.im_pos.le
    _ = _ := by ring

/-- A weight-zero weak form descends through the cusps to a meromorphic function. -/
theorem exists_meromorphicFunction_of_weakForm {f : ℍ → ℂ} (hf : IsWeakForm H 0 f) :
    ∃ F : MeromorphicFunction (Curve H), ∀ τ : ℍ,
      F (ofQuotient (Quotient.mk _ τ)) = (f τ : OnePoint ℂ) := by
  have hinv : ∀ (s : projectiveGroup H) (τ : ℍ), f (s • τ) = f τ := by
    rintro ⟨_, s, hs, rfl⟩ τ
    change f (sl2zToPSL2R s • τ) = f τ
    rw [UpperHalfPlane.sl2zToPSL2R_smul]
    have h := hf.slash_eq s hs
    rw [TauCeti.ModularForm.SL_slash_zero] at h
    exact congrFun h τ
  have hgrowth : ∀ C : (projectiveGroup H).CuspOrbit,
      ∃ (D : (projectiveGroup H).CuspDatum) (n : ℤ), D.cuspOrbit = C ∧
        (∀ᶠ z in atImInfty, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f (D.scaling⁻¹ • z)) ∧
        (fun z : ℍ ↦ f (D.scaling⁻¹ • z)) =O[atImInfty]
          fun z ↦ Real.exp (2 * Real.pi * n * z.im / D.width) := by
    intro C
    obtain ⟨s, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
    obtain ⟨D, hC, hS⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty s).exists_cuspDatum
      (σ := (sl2zToPSL2R s)⁻¹) (inv_smul_smul _ _)
    obtain ⟨r, hr⟩ := hf.exists_isBigO_exp s
    rw [TauCeti.ModularForm.SL_slash_zero] at hr
    obtain ⟨n, hn⟩ := cuspGrowthBound D.width_pos hr
    refine ⟨D, n, Subtype.ext ?_, .of_forall fun τ ↦ hf.mdifferentiable _, ?_⟩
    · rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hC]
    · simpa only [hS, inv_inv, UpperHalfPlane.sl2zToPSL2R_smul] using hn
  obtain ⟨F, hF, hpull⟩ := Fuchsian.exists_meromorphicAt_comp_ofQuotient hinv
    (fun τ ↦ RiemannSurface.meromorphicAt_of_eventually_mdifferentiableAt (.of_forall hf.mdifferentiable))
    hgrowth
  refine ⟨MeromorphicFunction.ofMeromorphic hF, fun τ ↦ ?_⟩
  rw [MeromorphicFunction.ofMeromorphic_apply_of_continuousAt]
  · exact congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) (congrFun hpull τ)
  · apply isOpenEmbedding_ofQuotient.continuousAt_iff.mp
    apply Continuous.continuousAt
    apply isQuotientMap_quotient_mk'.continuous_iff.mpr
    change Continuous ((F ∘ ofQuotient) ∘ Quotient.mk _)
    rw [Function.comp_assoc, hpull]
    exact hf.mdifferentiable.continuous

/-- The descended ratio of two same-weight cusp forms, with nonvanishing denominator upstairs. -/
def ratioOnCurve (f g : CuspForm (H.map (mapGL ℝ)) k) (hg : ∀ τ, g τ ≠ 0) :
    MeromorphicFunction (Curve H) :=
  (exists_meromorphicFunction_of_weakForm (weakRatio f g hg)).choose

@[simp]
theorem ratioOnCurve_apply_ofQuotient (f g : CuspForm (H.map (mapGL ℝ)) k)
    (hg : ∀ τ, g τ ≠ 0) (τ : ℍ) :
    ratioOnCurve f g hg (ofQuotient (Quotient.mk _ τ)) = ((f τ / g τ : ℂ) : OnePoint ℂ) :=
  (exists_meromorphicFunction_of_weakForm (weakRatio f g hg)).choose_spec τ

end
end Paper60.Analytic

namespace Paper60.Level63

open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open Subgroup.CompactifiedQuotient
open scoped UpperHalfPlane

theorem etaCuspForm_ne_zero (i : Fin 7) (τ : ℍ) : etaCuspForm i τ ≠ 0 := by
  rw [show etaCuspForm i τ = TauCeti.ModularForm.etaQuotient 63 (etaExponent i) τ by rfl]
  exact TauCeti.ModularForm.etaQuotient_ne_zero 63 (etaExponent i) τ.im_pos

/-- The ratio of a weight-two cusp form to the first eta quotient on the actual level-63 curve. -/
noncomputable def etaCuspRatio (f : CuspForm etaLevel63 2) :
    MeromorphicFunction (Analytic.Curve (gammaDelta 63 delta63)) :=
  Analytic.ratioOnCurve f (etaCuspForm 0) (etaCuspForm_ne_zero 0)

@[simp]
theorem etaCuspRatio_apply_ofQuotient (f : CuspForm etaLevel63 2) (τ : ℍ) :
    etaCuspRatio f (ofQuotient (Quotient.mk _ τ)) =
      ((f τ / etaCuspForm 0 τ : ℂ) : OnePoint ℂ) :=
  Analytic.ratioOnCurve_apply_ofQuotient f _ (etaCuspForm_ne_zero 0) τ

@[simp]
theorem etaCuspRatio_finitePart_ofQuotient (f : CuspForm etaLevel63 2) (τ : ℍ) :
    (etaCuspRatio f).finitePart (ofQuotient (Quotient.mk _ τ)) =
      f τ / etaCuspForm 0 τ :=
  MeromorphicFunction.finitePart_of_eq_coe (etaCuspRatio_apply_ofQuotient f τ)

private theorem ext_etaCuspRatioOnInterior
    {F G : MeromorphicFunction (Analytic.Curve (gammaDelta 63 delta63))}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-- Dividing cusp forms by the first eta quotient is an injective linear map
into the meromorphic function field of the actual compact curve. -/
noncomputable def etaCuspRatioLinear : CuspForm etaLevel63 2 →ₗ[ℂ]
    MeromorphicFunction (Analytic.Curve (gammaDelta 63 delta63)) where
  toFun := etaCuspRatio
  map_add' f g := by
    apply ext_etaCuspRatioOnInterior
    intro τ
    rw [MeromorphicFunction.add_apply_of_eq_coe (etaCuspRatio_apply_ofQuotient f τ)
      (etaCuspRatio_apply_ofQuotient g τ), etaCuspRatio_apply_ofQuotient]
    rw [add_apply, add_div]
  map_smul' c f := by
    apply ext_etaCuspRatioOnInterior
    intro τ
    rw [Algebra.smul_def]
    simp only [RingHom.id_apply]
    rw [MeromorphicFunction.mul_apply_of_eq_coe
      (congrFun (MeromorphicFunction.coe_algebraMap c) _) (etaCuspRatio_apply_ofQuotient f τ),
      etaCuspRatio_apply_ofQuotient]
    simp [mul_div_assoc]

theorem etaCuspRatioLinear_injective : Function.Injective etaCuspRatioLinear := by
  intro f g he
  ext τ
  have H := congrArg (fun F : MeromorphicFunction (Analytic.Curve (gammaDelta 63 delta63)) =>
    F.finitePart (ofQuotient (Quotient.mk _ τ))) he
  change (etaCuspRatio f).finitePart _ = (etaCuspRatio g).finitePart _ at H
  rw [etaCuspRatio_finitePart_ofQuotient, etaCuspRatio_finitePart_ofQuotient] at H
  exact (div_left_inj₀ (etaCuspForm_ne_zero 0 τ)).mp H

end Paper60.Level63
