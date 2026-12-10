import Paper60.Level63CuspRatios
import Paper60.Exceptional108Work.Eta108
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.Order
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Tower
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian
import TauCeti.Analysis.Complex.UpperHalfPlane.QExpansion.Order
import TauCeti.Analysis.Meromorphic.Order

/-!
# Ratios of weight-two cusp forms on `X₀(108)` and their orders at the cusps

`ratio f = f / η(6τ)²η(18τ)²` descends to a meromorphic function on the actual compact curve
`X₀(108)`.  The denominator (eta form `3`, Harrison's `e₆/2`) has no zeros on `ℍ` and order
exactly `2` at each of the 18 cusps, so every ratio has at most simple poles, all at cusps.
-/

namespace Paper60.Exceptional108

open TauCeti TauCeti.RiemannSurface UpperHalfPlane CongruenceSubgroup Filter
open Matrix.SpecialLinearGroup Subgroup.CompactifiedQuotient TauCeti.ModularForm
open scoped MatrixGroups ModularForm UpperHalfPlane Manifold BigOperators

noncomputable section

/-- The actual compact curve `X₀(108)`. -/
abbrev X108 := Analytic.Curve (gammaDelta 108 ⊤)

theorem gammaDelta108_top : gammaDelta 108 ⊤ = Gamma0 108 := by
  rw [gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

private abbrev H := gammaDelta 108 ⊤
private abbrev Γ := Analytic.projectiveGroup H
private abbrev Γ₀ := Analytic.projectiveGroup (Gamma0 108)
private theorem coverLe : Γ ≤ Γ₀ := Subgroup.map_mono (gammaDelta_le_gamma0 108 ⊤)

/-- The descended ratio `f / η(6τ)²η(18τ)²`. -/
def ratio (f : CuspForm G108 2) : MeromorphicFunction X108 :=
  Analytic.ratioOnCurve f (etaForm 3) (etaForm_ne_zero 3)

@[simp]
theorem ratio_apply_ofQuotient (f : CuspForm G108 2) (τ : ℍ) :
    ratio f (ofQuotient (Quotient.mk _ τ)) = ((f τ / etaForm 3 τ : ℂ) : OnePoint ℂ) :=
  Analytic.ratioOnCurve_apply_ofQuotient f _ (etaForm_ne_zero 3) τ

@[simp]
theorem ratio_finitePart_ofQuotient (f : CuspForm G108 2) (τ : ℍ) :
    (ratio f).finitePart (ofQuotient (Quotient.mk _ τ)) = f τ / etaForm 3 τ :=
  MeromorphicFunction.finitePart_of_eq_coe (ratio_apply_ofQuotient f τ)

theorem ext_onInterior {F G : MeromorphicFunction X108}
    (he : ∀ τ : ℍ, F (ofQuotient (Quotient.mk _ τ)) = G (ofQuotient (Quotient.mk _ τ))) :
    F = G := by
  apply MeromorphicFunction.ext
  exact congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous (by
    rintro _ ⟨p, rfl⟩
    exact Quotient.inductionOn p he))

/-- Division by the eta form as a linear map into the meromorphic function field. -/
def ratioLinear : CuspForm G108 2 →ₗ[ℂ] MeromorphicFunction X108 where
  toFun := ratio
  map_add' f g := by
    apply ext_onInterior
    intro τ
    rw [MeromorphicFunction.add_apply_of_eq_coe (ratio_apply_ofQuotient f τ)
      (ratio_apply_ofQuotient g τ), ratio_apply_ofQuotient]
    rw [ModularForm.add_apply, add_div]
  map_smul' c f := by
    apply ext_onInterior
    intro τ
    rw [Algebra.smul_def]
    simp only [RingHom.id_apply]
    rw [MeromorphicFunction.mul_apply_of_eq_coe
      (congrFun (MeromorphicFunction.coe_algebraMap c) _) (ratio_apply_ofQuotient f τ),
      ratio_apply_ofQuotient]
    simp [mul_div_assoc]

theorem ratioLinear_apply (f : CuspForm G108 2) : ratioLinear f = ratio f := rfl

theorem ratio_injective : Function.Injective ratio := by
  intro f g he
  ext τ
  have h := congrArg (fun F : MeromorphicFunction X108 => F.finitePart (ofQuotient (Quotient.mk _ τ))) he
  simp only [ratio_finitePart_ofQuotient] at h
  exact (div_left_inj₀ (etaForm_ne_zero 3 τ)).mp h

/-- The ratio of the denominator to itself is `1`. -/
theorem ratio_self : ratio (etaForm 3) = 1 := by
  apply ext_onInterior
  intro τ
  rw [ratio_apply_ofQuotient, div_self (etaForm_ne_zero 3 τ)]
  exact (congrFun MeromorphicFunction.coe_one _).symm

/-! ### Widths and slashed expansions at the cusps -/

private theorem normalizedWidth (s : SL(2, ℤ)) (D : Γ.CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) : D.width = cuspWidthGamma0 108 s := by
  let E := cuspDatumGamma0 108 s
  have he : D.scaling = E.scaling := hD
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul coverLe D E he
  have hi : Subgroup.CuspDatum.widthIndex coverLe D E he = 1 := by
    rw [Subgroup.CuspDatum.widthIndex_eq_relIndex]
    have htop : Γ.subgroupOf Γ₀ = ⊤ := by
      rw [Subgroup.subgroupOf_eq_top]
      change Analytic.projectiveGroup (Gamma0 108) ≤ Analytic.projectiveGroup (gammaDelta 108 ⊤)
      rw [gammaDelta108_top]
    rw [htop, Subgroup.relIndex_top_left]
  rw [hw, hi, Nat.cast_one, one_mul]
  rfl

private theorem cuspPeriod (f : CuspForm G108 2) (s : SL(2, ℤ)) :
    Function.Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ UpperHalfPlane.ofComplex)
      (cuspWidthGamma0 108 s : ℝ) :=
  UpperHalfPlane.periodic_comp_ofComplex fun τ ↦ by
    let n := cuspWidthGamma0 108 s
    have hT := TauCeti.ModularForm.slash_T_zpow_apply 2 n ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ
    rw [zpow_natCast, Int.cast_natCast] at hT
    change ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ((n : ℝ) +ᵥ τ) = _
    rw [← hT, ← SlashAction.slash_mul,
      show s * ModularGroup.T ^ n = s * ModularGroup.T ^ n * s⁻¹ * s by group,
      SlashAction.slash_mul]
    have hg : s * ModularGroup.T ^ n * s⁻¹ ∈ H := by
      have hm := (cuspGeneratorGamma0 108 s).property
      simp only [coe_cuspGeneratorGamma0, zpow_natCast] at hm
      change _ ∈ gammaDelta 108 ⊤
      rw [gammaDelta108_top]
      exact hm
    rw [(ModularFormClass.isWeakForm (Γ := H) f).slash_eq _ hg]

private def slashed (f : CuspForm G108 2) (s : SL(2, ℤ)) : ℍ → ℂ :=
  (f : ℍ → ℂ) ∣[(2 : ℤ)] s

private theorem analytic_slashed (f : CuspForm G108 2) (s : SL(2, ℤ)) :
    AnalyticAt ℂ (cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed f s)) 0 := by
  exact analyticAt_cuspFunction_zero (by exact_mod_cast cuspWidthGamma0_pos 108 s)
    (cuspPeriod f s) ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
    (ModularFormClass.bdd_at_infty_slash f s)

private theorem slashed_cuspFunction_zero (f : CuspForm G108 2) (s : SL(2, ℤ)) :
    cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed f s) 0 = 0 := by
  rw [cuspFunction_apply_zero (by exact_mod_cast cuspWidthGamma0_pos 108 s)
    (analytic_slashed f s) (cuspPeriod f s)]
  exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero

private theorem exists_datum (s : SL(2, ℤ)) :
    ∃ D : Γ.CuspDatum, D.scaling = (sl2zToPSL2R s)⁻¹ ∧ D.cuspOrbit = H.cuspOrbitOfSL2Z s := by
  obtain ⟨D, hc, hD⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty s).exists_cuspDatum
    (σ := (sl2zToPSL2R s)⁻¹) (inv_smul_smul _ _)
  refine ⟨D, hD, ?_⟩
  apply Subtype.ext
  rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]

/-- The meromorphic order of the ratio at the cusp `s∞`, expressed through the two
slashed cusp functions. -/
private theorem ratio_order_eq (f : CuspForm G108 2) (s : SL(2, ℤ)) :
    MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s)) (ratio f) =
      _root_.meromorphicOrderAt (cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed f s) /
        cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed (etaForm 3) s)) 0 := by
  obtain ⟨D, hD, he⟩ := exists_datum s
  rw [← he, MeromorphicFunction.order_apply,
    meromorphicOrderAt_ofCusp D (ratio_finitePart_ofQuotient f)]
  rw [Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, normalizedWidth s D hD]
  have hq : (fun τ : ℍ ↦ f (sl2zToPSL2R s • τ) / etaForm 3 (sl2zToPSL2R s • τ)) =
      slashed f s / slashed (etaForm 3) s := by
    simp_rw [UpperHalfPlane.sl2zToPSL2R_smul]
    simpa [slashed, TauCeti.ModularForm.SL_slash_zero] using
      (_root_.ModularForm.div_slash_SL2 2 2 s (f : ℍ → ℂ) (etaForm 3 : ℍ → ℂ))
  rw [hq]
  exact _root_.meromorphicOrderAt_congr
    (TauCeti.UpperHalfPlane.cuspFunction_map₂_eventuallyEq (· / ·) (slashed f s) (slashed (etaForm 3) s))

/-- The denominator has order exactly two at every cusp. -/
private theorem denominator_order (s : SL(2, ℤ)) :
    (cuspWidthGamma0 108 s : ℚ) * etaQuotientOrder 108 (etaExp 3) (s 1 0) = 2 := by
  let c := (s 1 0).natAbs
  have check : ∀ a : Fin 108,
      ((108 / (108 : ℕ).gcd (a.val ^ 2) : ℕ) : ℚ) *
        etaQuotientOrder 108 (etaExp 3) ((108 : ℕ).gcd a.val) = 2 := by decide +kernel
  have hg : (108 : ℕ).gcd c = (108 : ℕ).gcd (c % 108) :=
    (Nat.gcd_rec 108 c).trans (Nat.gcd_comm _ _)
  have hg₂ : (108 : ℕ).gcd (c ^ 2) = (108 : ℕ).gcd ((c % 108) ^ 2) := by
    rw [Nat.gcd_rec 108 (c ^ 2), Nat.gcd_rec 108 ((c % 108) ^ 2), Nat.pow_mod]
  rw [cuspWidthGamma0_def, ← etaQuotientOrder_gcd]
  change ((108 / (108 : ℕ).gcd (c ^ 2) : ℕ) : ℚ) *
    etaQuotientOrder 108 (etaExp 3) ((108 : ℕ).gcd c) = 2
  rw [hg₂, hg]
  exact check ⟨c % 108, Nat.mod_lt _ (by decide)⟩

private theorem denominator_meromorphicOrder (s : SL(2, ℤ)) :
    _root_.meromorphicOrderAt (cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed (etaForm 3) s)) 0
      = (2 : ℕ) := by
  have hq := etaQuotient_slash_qExpansion_order 108 (etaExp 3) (eta_weight 3) s
    (denominator_order s)
  have hG := analytic_slashed (etaForm 3) s
  rw [hG.meromorphicOrderAt_eq, ← qExpansion_order_eq_analyticOrderAt_cuspFunction hG]
  simp only [slashed, coe_etaForm]
  rw [hq]
  rfl

/-- **Poles of the ratios.**  At every cusp, every ratio has order at least `-1`. -/
theorem ratio_order_cusp_ge (f : CuspForm G108 2) (s : SL(2, ℤ)) :
    ((-1 : ℤ) : WithTop ℤ) ≤ MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s)) (ratio f) := by
  rw [ratio_order_eq]
  have hF := analytic_slashed f s
  have hG := analytic_slashed (etaForm 3) s
  rw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, denominator_meromorphicOrder]
  have hFp : 0 < _root_.meromorphicOrderAt (cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed f s)) 0 :=
    (hF.meromorphicOrderAt_pos_iff_eq_zero).mpr (slashed_cuspFunction_zero f s)
  by_cases htop : _root_.meromorphicOrderAt (cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed f s)) 0 = ⊤
  · simp [htop]
  lift _root_.meromorphicOrderAt (cuspFunction (cuspWidthGamma0 108 s : ℝ) (slashed f s)) 0 to ℤ
    using htop with m hm
  have hm' : (0 : ℤ) < m := by exact_mod_cast hFp
  change ((-1 : ℤ) : WithTop ℤ) ≤ ↑(m - ((2 : ℕ) : ℤ))
  exact_mod_cast (show (-1 : ℤ) ≤ m - 2 by omega)

/-- If a numerator eta form has order exactly one at the cusp `s∞`, the ratio has a simple pole. -/
theorem ratio_eta_order_cusp (j : Fin 10) (s : SL(2, ℤ))
    (h1 : (cuspWidthGamma0 108 s : ℚ) * etaQuotientOrder 108 (etaExp j) (s 1 0) = 1) :
    MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z s)) (ratio (etaForm j)) =
      ((-1 : ℤ) : WithTop ℤ) := by
  rw [ratio_order_eq]
  have hF := analytic_slashed (etaForm j) s
  have hG := analytic_slashed (etaForm 3) s
  rw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, denominator_meromorphicOrder]
  have hq := etaQuotient_slash_qExpansion_order 108 (etaExp j) (eta_weight j) s h1
  have hFn : _root_.meromorphicOrderAt (cuspFunction (cuspWidthGamma0 108 s : ℝ)
      (slashed (etaForm j) s)) 0 = (1 : ℕ) := by
    rw [hF.meromorphicOrderAt_eq, ← qExpansion_order_eq_analyticOrderAt_cuspFunction hF]
    simp only [slashed, coe_etaForm]
    rw [hq]
    rfl
  rw [hFn]
  rfl

/-- At `∞` the order of the ratio is the Fourier order of the numerator minus two. -/
theorem ratio_order_infty (f : CuspForm G108 2) (n : ℕ) (hn : (qExpansion 1 f).order = n) :
    MeromorphicFunction.order (ofCusp (H.cuspOrbitOfSL2Z 1)) (ratio f) = ((n - 2 : ℤ) : WithTop ℤ) := by
  rw [ratio_order_eq]
  have hF := analytic_slashed f 1
  have hG := analytic_slashed (etaForm 3) 1
  rw [meromorphicOrderAt_div hF.meromorphicAt hG.meromorphicAt, denominator_meromorphicOrder]
  have hFn : _root_.meromorphicOrderAt (cuspFunction (cuspWidthGamma0 108 1 : ℝ)
      (slashed f 1)) 0 = n := by
    rw [hF.meromorphicOrderAt_eq, ← qExpansion_order_eq_analyticOrderAt_cuspFunction hF]
    simp only [slashed, cuspWidthGamma0_one, SlashAction.slash_one, Nat.cast_one]
    rw [hn]
    rfl
  rw [hFn]
  rfl

#print axioms ratio_order_cusp_ge
#print axioms ratio_eta_order_cusp
#print axioms ratio_order_infty

end
end Paper60.Exceptional108
