import Paper60.OpusBases.W2.Orders
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Cusp.LocalMultiplicity
import TauCeti.Analysis.Complex.Fuchsian.LevelOne.Cusp
import TauCeti.Analysis.Complex.Fuchsian.Cusp.Conj
import TauCeti.Analysis.Complex.UpperHalfPlane.PSL.Translation
import TauCeti.Analysis.Complex.UpperHalfPlane.QExpansion.Order
import TauCeti.Analysis.Analytic.Order
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Cusp.Count
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.Fuchsian

/-! # Orders of `f⁶/Δ` at the cusps

Let `f` be a weight-two cusp form on a finite-index `H ≤ SL(2, ℤ)` and `C` a cusp of `X(H)`, with
local multiplicity `w` over `X(1)` (its width). Then `f⁶/Δ` has order `6n − w` at `C` for some
`n ≥ 1` (`cusp_sixth`): in the local parameter `q_w` at `C`, `f` vanishes to order `n ≥ 1` and the
level-one form `Δ = q + ⋯ = q_w^w + ⋯` to order `w`.
-/

namespace Paper60.OpusBases.W2

open TauCeti TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient MulAction
open ModularForm Function Filter Matrix.ProjectiveSpecialLinearGroup
open scoped MatrixGroups ModularForm Manifold Topology

noncomputable section

variable {H : Subgroup SL(2, ℤ)}

/-! ### The discriminant in the width-`w` parameter -/

theorem natCast_mem_strictPeriods (w : ℕ) : (w : ℝ) ∈ (𝒮ℒ).strictPeriods := by
  simpa using nsmul_mem one_mem_strictPeriods_SL w

theorem analyticAt_cuspFunction_discriminant {w : ℝ} (hw : 0 < w)
    (hwp : w ∈ (𝒮ℒ).strictPeriods) : AnalyticAt ℂ (cuspFunction w discriminant) 0 := by
  rw [← CuspForm.coe_discriminant]
  exact ModularFormClass.analyticAt_cuspFunction_zero CuspForm.discriminant hw hwp

theorem qExpansion_order_discriminant : (qExpansion 1 discriminant).order = 1 := by
  rw [show (1 : ℕ∞) = ((1 : ℕ) : ℕ∞) from rfl, PowerSeries.order_eq_nat]
  refine ⟨?_, fun i hi ↦ ?_⟩
  · rw [discriminant_qExpansion_coeff_one]
    exact one_ne_zero
  · obtain rfl : i = 0 := by omega
    rw [← CuspForm.coe_discriminant]
    exact CuspFormClass.qExpansion_coeff_zero CuspForm.discriminant one_pos one_mem_strictPeriods_SL

theorem analyticOrderAt_cuspFunction_one_discriminant :
    analyticOrderAt (cuspFunction 1 discriminant) 0 = 1 := by
  rw [← TauCeti.qExpansion_order_eq_analyticOrderAt_cuspFunction
    (analyticAt_cuspFunction_discriminant one_pos one_mem_strictPeriods_SL),
    qExpansion_order_discriminant]

/-- In the width-`w` parameter, `Δ` is the width-one cusp function of `Δ` composed with `q ↦ q^w`. -/
theorem cuspFunction_discriminant_eq {w : ℕ} (hw : 0 < w) {q : ℂ} (hq0 : q ≠ 0) (hq : ‖q‖ < 1) :
    cuspFunction (w : ℝ) discriminant q = cuspFunction 1 discriminant (q ^ w) := by
  have hw' : (0 : ℝ) < w := by exact_mod_cast hw
  let τ : ℍ := ⟨Periodic.invQParam (w : ℝ) q, Periodic.im_invQParam_pos_of_norm_lt_one hw' hq hq0⟩
  have h1 : Periodic.qParam (w : ℝ) (τ : ℂ) = q := Periodic.qParam_right_inv hw'.ne' hq0
  have hwc : (w : ℂ) ≠ 0 := by exact_mod_cast hw.ne'
  have h2 : Periodic.qParam 1 (τ : ℂ) = q ^ w := by
    rw [← h1, Periodic.qParam, Periodic.qParam, ← Complex.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  have hper (v : ℕ) := SlashInvariantFormClass.periodic_comp_ofComplex CuspForm.discriminant
    (natCast_mem_strictPeriods v)
  calc cuspFunction (w : ℝ) discriminant q
      = cuspFunction (w : ℝ) discriminant (Periodic.qParam (w : ℝ) (τ : ℂ)) := by rw [h1]
    _ = discriminant τ := by
      rw [← CuspForm.coe_discriminant]
      exact eq_cuspFunction τ hw'.ne' (hper w)
    _ = cuspFunction 1 discriminant (Periodic.qParam 1 (τ : ℂ)) := by
      rw [← CuspForm.coe_discriminant]
      exact (eq_cuspFunction τ one_ne_zero (by simpa using hper 1)).symm
    _ = cuspFunction 1 discriminant (q ^ w) := by rw [h2]

/-- **`Δ` has order `w` in the width-`w` parameter.** -/
theorem meromorphicOrderAt_cuspFunction_discriminant {w : ℕ} (hw : 0 < w) :
    _root_.meromorphicOrderAt (cuspFunction (w : ℝ) discriminant) 0 = (w : ℤ) := by
  have ha1 := analyticAt_cuspFunction_discriminant one_pos one_mem_strictPeriods_SL
  have hcomp : AnalyticAt ℂ (fun q : ℂ ↦ cuspFunction 1 discriminant (q ^ w)) 0 := by
    have ha0 : AnalyticAt ℂ (cuspFunction 1 discriminant) ((0 : ℂ) ^ w) := by
      simpa [zero_pow hw.ne'] using ha1
    have hpw : AnalyticAt ℂ (fun q : ℂ ↦ q ^ w) 0 := by fun_prop
    exact AnalyticAt.comp (g := cuspFunction 1 discriminant) (f := fun q : ℂ ↦ q ^ w) ha0 hpw
  have heq : cuspFunction (w : ℝ) discriminant =ᶠ[𝓝[≠] 0]
      fun q : ℂ ↦ cuspFunction 1 discriminant (q ^ w) := by
    filter_upwards [self_mem_nhdsWithin,
      nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℂ) one_pos)] with q hq0 hq
    exact cuspFunction_discriminant_eq hw hq0 (by simpa using hq)
  rw [_root_.meromorphicOrderAt_congr heq, hcomp.meromorphicOrderAt_eq,
    analyticOrderAt_comp_pow_zero ha1 hw, analyticOrderAt_cuspFunction_one_discriminant]
  simp

/-! ### Cusp data with integral scaling -/

variable [H.FiniteIndex]

/-- The cusp `s ∞` has a cusp datum with scaling `s⁻¹`. -/
theorem exists_cuspDatum (s : SL(2, ℤ)) :
    ∃ D : (Analytic.projectiveGroup H).CuspDatum, D.scaling = (sl2zToPSL2R s)⁻¹ ∧
      D.cuspOrbit = H.cuspOrbitOfSL2Z s := by
  obtain ⟨D, hc, hD⟩ := (H.isCuspPoint_map_sl2zToPSL2R_smul_infty s).exists_cuspDatum
    (σ := (sl2zToPSL2R s)⁻¹) (inv_smul_smul _ _)
  refine ⟨D, hD, Subtype.ext ?_⟩
  rw [Subgroup.CuspDatum.cuspOrbit_val, Subgroup.cuspOrbitOfSL2Z_val, hc]

/-- **Slashed weight-two forms are periodic with the cusp width.** -/
theorem slash_periodic {F : Type*} [FunLike F ℍ ℂ]
    [ModularFormClass F (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2] (f : F) (s : SL(2, ℤ))
    (D : (Analytic.projectiveGroup H).CuspDatum) (hD : D.scaling = (sl2zToPSL2R s)⁻¹) :
    Periodic (((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∘ ofComplex) D.width := by
  apply UpperHalfPlane.periodic_comp_ofComplex
  intro τ
  obtain ⟨γ, hγ, hγg⟩ := Subgroup.mem_map.mp D.generator.property
  have hM : sl2zToPSL2R (s⁻¹ * γ * s) = upperRightHom D.width := by
    rw [map_mul, map_mul, map_inv, hγg, ← D.scaling_mul_generator_mul_inv, hD, inv_inv]
  have hact : (s⁻¹ * γ * s) • τ = D.width +ᵥ τ := by
    rw [← UpperHalfPlane.sl2zToPSL2R_smul, hM, TauCeti.UpperHalfPlane.upperRightHom_smul]
  have hent := TauCeti.UpperHalfPlane.entries_of_coe_eq_upperRightHom
    (M := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (s⁻¹ * γ * s)) hM
  have hinv : ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) ∣[(2 : ℤ)] (s⁻¹ * γ * s) =
      (f : ℍ → ℂ) ∣[(2 : ℤ)] s := by
    rw [← SlashAction.slash_mul, show s * (s⁻¹ * γ * s) = γ * s by group, SlashAction.slash_mul,
      (ModularFormClass.isWeakForm (Γ := H) f).slash_eq γ hγ]
  have h := congrFun hinv τ
  rw [ModularForm.SL_slash_apply, hact] at h
  have hden : denom (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
      (Int.castRingHom ℝ) (s⁻¹ * γ * s))) τ ^ (-(2 : ℤ)) = 1 := by
    have hd := TauCeti.UpperHalfPlane.denom_of_coe_eq_upperRightHom
      (M := Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (s⁻¹ * γ * s)) hM τ
    have hd' : denom (Matrix.SpecialLinearGroup.toGL (Matrix.SpecialLinearGroup.map
        (Int.castRingHom ℝ) (s⁻¹ * γ * s))) τ =
        ((Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ) (s⁻¹ * γ * s) 1 1 : ℝ) : ℂ) := by
      rw [← hd]
      rfl
    rw [hd', zpow_neg, zpow_ofNat, inv_eq_one, sq, ← Complex.ofReal_mul, hent.2,
      Complex.ofReal_one]
  rw [hden, mul_one] at h
  exact h

/-! ### Widths are local multiplicities over `X(1)` -/

omit [H.FiniteIndex] in
theorem sl2zToPSL2R_mem_range (s : SL(2, ℤ)) : sl2zToPSL2R s ∈ psl2zToPSL2R.range :=
  (⊤ : Subgroup SL(2, ℤ)).map_sl2zToPSL2R_le_range_psl2zToPSL2R
    (Subgroup.mem_map_of_mem _ trivial)

/-- The level-one cusp datum with scaling `s⁻¹`; it has width one. -/
def levelOneDatum (s : SL(2, ℤ)) : psl2zToPSL2R.range.CuspDatum :=
  TauCeti.ModularGroup.cuspDatumInfty.conj
    (Subgroup.conjAct_pointwise_smul_eq_self (Subgroup.le_normalizer (sl2zToPSL2R_mem_range s)))

omit [H.FiniteIndex] in
theorem levelOneDatum_scaling (s : SL(2, ℤ)) :
    (levelOneDatum s).scaling = (sl2zToPSL2R s)⁻¹ := by
  rw [levelOneDatum, Subgroup.CuspDatum.conj_scaling,
    TauCeti.ModularGroup.cuspDatumInfty_scaling, one_mul]

omit [H.FiniteIndex] in
theorem levelOneDatum_width (s : SL(2, ℤ)) : (levelOneDatum s).width = 1 := by
  rw [levelOneDatum, Subgroup.CuspDatum.conj_width, TauCeti.ModularGroup.cuspDatumInfty_width]

/-- **The width of a cusp is its local multiplicity over `X(1)`.** -/
theorem localMultiplicity_eq_width (s : SL(2, ℤ)) (D : (Analytic.projectiveGroup H).CuspDatum)
    (hD : D.scaling = (sl2zToPSL2R s)⁻¹) :
    (localMultiplicity (Subgroup.compactifiedQuotientMap
      H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) (ofCusp D.cuspOrbit) : ℝ) = D.width := by
  have h := H.map_sl2zToPSL2R_le_range_psl2zToPSL2R
  have hσ : D.scaling = (levelOneDatum s).scaling := by rw [hD, levelOneDatum_scaling]
  have hw := Subgroup.CuspDatum.width_eq_widthIndex_mul h D (levelOneDatum s) hσ
  rw [levelOneDatum_width, mul_one] at hw
  rw [localMultiplicity_compactifiedQuotientMap_ofCusp_eq_widthIndex h D _ hσ]
  exact hw.symm

/-! ### The order of `f⁶/Δ` at a cusp -/

omit [H.FiniteIndex] in
/-- Away from `0` a cusp function is the function at the corresponding point. -/
theorem cuspFunction_of_ne_zero {w : ℝ} (u : ℍ → ℂ) {q : ℂ} (hq : q ≠ 0) :
    cuspFunction w u q = u (ofComplex (Periodic.invQParam w q)) := by
  simp only [cuspFunction, Periodic.cuspFunction, Function.update_of_ne hq, Function.comp_apply]

omit [H.FiniteIndex] in
theorem slash_sixth_eq {F : Type*} [FunLike F ℍ ℂ] (f : F) (s : SL(2, ℤ)) (τ : ℍ) :
    ((f : ℍ → ℂ) ^ 6 * discriminant⁻¹) (s • τ) =
      ((f : ℍ → ℂ) ∣[(2 : ℤ)] s) τ ^ 6 * discriminant⁻¹ τ := by
  have e1 := congrFun (isWeakForm_inv_discriminant.slash_eq s trivial) τ
  rw [ModularForm.SL_slash_apply] at e1
  rw [ModularForm.SL_slash_apply]
  have hd := denom_ne_zero (s : GL (Fin 2) ℝ) τ
  rw [← e1]
  simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, zpow_neg, inv_inv]
  generalize denom (s : GL (Fin 2) ℝ) τ = d at hd ⊢
  rw [show (12 : ℤ) = ((12 : ℕ) : ℤ) from rfl, zpow_natCast]
  field_simp

/-- **The order of `f⁶/Δ` at a cusp.** For a weight-two cusp form `f` with `f⁶/Δ ≠ 0` and a cusp
`C` of local multiplicity `w` over `X(1)`, the order of `f⁶/Δ` at `C` is `6n − w` with `n ≥ 1`. -/
theorem cusp_sixth {F : Type*} [FunLike F ℍ ℂ]
    [CuspFormClass F (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2] (f : F)
    (hA : descend _ (isWeakForm_sixth (ModularFormClass.isWeakForm (Γ := H) f)) ≠ 0)
    (C : (Analytic.projectiveGroup H).CuspOrbit) :
    ∃ n : ℕ, 1 ≤ n ∧ MeromorphicFunction.order (ofCusp C)
        (descend _ (isWeakForm_sixth (ModularFormClass.isWeakForm (Γ := H) f))) =
      (((6 * n : ℕ) : ℤ) - (localMultiplicity (Subgroup.compactifiedQuotientMap
        H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) (ofCusp C) : ℤ) : ℤ) := by
  obtain ⟨s, rfl⟩ := H.cuspOrbitOfSL2Z_surjective C
  obtain ⟨D, hD, hDC⟩ := exists_cuspDatum (H := H) s
  rw [← hDC]
  set A := descend _ (isWeakForm_sixth (ModularFormClass.isWeakForm (Γ := H) f))
  set w := localMultiplicity (Subgroup.compactifiedQuotientMap
    H.map_sl2zToPSL2R_le_range_psl2zToPSL2R) (ofCusp D.cuspOrbit) with hwdef
  have hwD : (w : ℝ) = D.width := localMultiplicity_eq_width s D hD
  have hw0 : 0 < w := by
    have := D.width_pos
    rw [← hwD] at this
    exact_mod_cast this
  have hw0' : (0 : ℝ) < w := by exact_mod_cast hw0
  set ψ := (f : ℍ → ℂ) ∣[(2 : ℤ)] s
  have hper : Periodic (ψ ∘ ofComplex) (w : ℝ) := hwD ▸ slash_periodic f s D hD
  have hψa : AnalyticAt ℂ (cuspFunction (w : ℝ) ψ) 0 :=
    analyticAt_cuspFunction_zero hw0' hper
      ((ModularFormClass.isWeakForm (Γ := H) f).slash s).mdifferentiable
      (ModularFormClass.bdd_at_infty_slash f s)
  have hψ0 : cuspFunction (w : ℝ) ψ 0 = 0 := by
    rw [cuspFunction_apply_zero hw0' hψa hper]
    exact (CuspFormClass.zero_at_infty_slash f s).valueAtInfty_eq_zero
  have hΔa := analyticAt_cuspFunction_discriminant hw0' (natCast_mem_strictPeriods w)
  have hord : MeromorphicFunction.order (ofCusp D.cuspOrbit) A =
      _root_.meromorphicOrderAt
        (cuspFunction (w : ℝ) ψ ^ 6 * (cuspFunction (w : ℝ) discriminant)⁻¹) 0 := by
    rw [MeromorphicFunction.order_apply, meromorphicOrderAt_ofCusp D (descend_finitePart _ _),
      Subgroup.CuspDatum.cuspExtension_def, hD, inv_inv, ← hwD]
    apply _root_.meromorphicOrderAt_congr
    filter_upwards [self_mem_nhdsWithin] with q hq
    have hq' : q ≠ 0 := hq
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply, cuspFunction_of_ne_zero _ hq',
      UpperHalfPlane.sl2zToPSL2R_smul]
    simpa only [Pi.mul_apply, Pi.pow_apply, Pi.inv_apply] using
      slash_sixth_eq f s (ofComplex (Periodic.invQParam (w : ℝ) q))
  rw [_root_.meromorphicOrderAt_mul (hψa.meromorphicAt.pow 6) hΔa.meromorphicAt.inv,
    _root_.meromorphicOrderAt_pow hψa.meromorphicAt, _root_.meromorphicOrderAt_inv,
    meromorphicOrderAt_cuspFunction_discriminant hw0, hψa.meromorphicOrderAt_eq] at hord
  have hAo : MeromorphicFunction.order (ofCusp D.cuspOrbit) A ≠ ⊤ := by
    rw [Ne, AddValuation.top_iff]
    exact hA
  generalize hn : analyticOrderAt (cuspFunction (w : ℝ) ψ) 0 = n at hord
  induction n using ENat.recTopCoe with
  | top => simp [hord] at hAo
  | coe n =>
    have hn1 : 1 ≤ n := by
      rcases Nat.eq_zero_or_pos n with rfl | h
      · exact absurd hψ0 (hψa.analyticOrderAt_eq_zero.mp (by exact_mod_cast hn))
      · exact h
    refine ⟨n, hn1, ?_⟩
    rw [hord]
    simp only [ENat.map_natCast]
    push_cast
    rfl

end

end Paper60.OpusBases.W2
