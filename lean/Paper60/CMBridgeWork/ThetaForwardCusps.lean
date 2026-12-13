import Paper60.CMBridgeWork.ThetaForwardSeries

/-! # Cuspidality from the weight-two transformation law

On a bounded vertical strip put `y = im τ` and `R = ‖cτ + d‖²`.
The absolute value of each slashed summand of norm `n > 0` is bounded
by `√n exp(-2πny/R) / R`. The linear lower bound for the exponential
gives pointwise decay. Its quadratic lower bound gives a constant times
`n^(-3/2)` uniformly for `y ≥ 1`, since `R / y²` is bounded. Dominated
convergence and periodicity then give the cusp condition.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane Filter
open scoped NumberField MatrixGroups ModularForm nonZeroDivisors Manifold Topology

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)}
variable {D M : ℕ} [NeZero M]

private def thetaTerm (ξ : HeckeChar K σ f) (γ : SL(2, ℤ)) (τ : ℍ)
    (I : Ideal (𝓞 K)) : ℂ :=
  ((fun z : ℍ ↦ ξ.toFun I * Function.Periodic.qParam 1 z ^ absNorm I) ∣[(2 : ℤ)] γ) τ

private theorem thetaTerm_sum (ξ : HeckeChar K σ f) (γ : SL(2, ℤ)) (τ : ℍ) :
    ∑' I, thetaTerm ξ γ τ I = (thetaFunction ξ ∣[(2 : ℤ)] γ) τ := by
  simp only [thetaTerm, ModularForm.SL_slash_apply, thetaFunction, thetaIdealSum, tsum_mul_right]

private theorem thetaTerm_norm (ξ : HeckeChar K σ f) (γ : SL(2, ℤ)) (τ : ℍ)
    (I : Ideal (𝓞 K)) :
    ‖thetaTerm ξ γ τ I‖ =
      ‖ξ.toFun I‖ * Real.exp (-(2 * Real.pi * (absNorm I : ℝ) * (γ • τ).im)) *
        (γ • τ).im / τ.im := by
  rw [thetaTerm, ModularForm.SL_slash_apply, norm_mul, norm_mul, norm_pow,
    Function.Periodic.norm_qParam, div_one, ← Real.exp_natCast_mul, norm_zpow, zpow_neg,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  rw [show ((γ • τ : ℍ) : ℂ).im = (γ • τ).im from rfl,
    show (absNorm I : ℝ) * (-2 * Real.pi * (γ • τ).im) =
    -(2 * Real.pi * (absNorm I : ℝ) * (γ • τ).im) by ring]
  rw [ModularGroup.im_smul_eq_div_normSq, Complex.normSq_eq_norm_sq]
  field_simp

private theorem exp_decay {n t : ℝ} (hn : 0 < n) (ht : 0 < t) :
    Real.exp (-(2 * Real.pi * n * t)) * t ≤ 1 / n ∧
    Real.exp (-(2 * Real.pi * n * t)) * t ≤ 2 / (n ^ 2 * t) := by
  have he : n * t ≤ 2 * Real.pi * n * t := by
    have h : 1 ≤ 2 * Real.pi := by linarith [Real.pi_gt_three]
    simpa using mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hn.le) ht.le
  have h₁ := (show n * t ≤ n * t + 1 by linarith).trans
    ((Real.add_one_le_exp _).trans (Real.exp_le_exp.mpr he))
  have h₂ := (Real.pow_div_factorial_le_exp _ (mul_pos hn ht).le 2).trans
    (Real.exp_le_exp.mpr he)
  norm_num at h₂
  rw [Real.exp_neg]
  constructor
  · field_simp
    linarith
  · field_simp
    nlinarith

private theorem thetaTerm_decay (ξ : HeckeChar K σ f) (γ : SL(2, ℤ)) (τ : ℍ)
    (I : Ideal (𝓞 K)) :
    ‖thetaTerm ξ γ τ I‖ ≤ (‖ξ.toFun I‖ / absNorm I) / τ.im := by
  by_cases hi : I = ⊥
  · simp [thetaTerm_norm, hi, ξ.map_bot]
  have hn : 0 < (absNorm I : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr hi)
  rw [thetaTerm_norm, mul_assoc]
  apply div_le_div_of_nonneg_right _ τ.im_pos.le
  simpa only [mul_one_div] using mul_le_mul_of_nonneg_left
    (exp_decay hn (γ • τ).im_pos).1 (norm_nonneg (ξ.toFun I))

private theorem thetaTerm_bound (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hf : f ≠ ⊥)
    (γ : SL(2, ℤ)) (τ : ℍ) {C : ℝ} (hc : 0 ≤ C)
    (hτ : 1 / ((γ • τ).im * τ.im) ≤ C) (I : Ideal (𝓞 K)) :
    ‖thetaTerm ξ γ τ I‖ ≤ 2 * C * (absNorm I : ℝ) ^ (-(3 / 2 : ℝ)) := by
  by_cases hi : ξ.toFun I = 0
  · rw [thetaTerm_norm, hi, norm_zero, zero_mul, zero_mul, zero_div]
    positivity
  have hn : 0 < (absNorm I : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (absNorm_eq_zero_iff.not.mpr
      (show I ≠ ⊥ from fun e ↦ hi (e ▸ ξ.map_bot)))
  have hnorm := norm_sq_heckeChar hK hd ξ hf I hi
  have hpow : ‖ξ.toFun I‖ / (absNorm I : ℝ)^2 = (absNorm I : ℝ) ^ (-(3 / 2 : ℝ)) := by
    rw [show -(3 / 2 : ℝ) = 1 / 2 + (-2) by norm_num, Real.rpow_add hn, ← Real.sqrt_eq_rpow,
      Real.rpow_neg hn.le, Real.rpow_two, ← div_eq_mul_inv]
    rw [← hnorm, Real.sqrt_sq (norm_nonneg _)]
  rw [thetaTerm_norm, mul_assoc]
  calc
    _ ≤ ‖ξ.toFun I‖ * (2 / ((absNorm I : ℝ)^2 * (γ • τ).im)) / τ.im := by
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
        (exp_decay hn (γ • τ).im_pos).2 (norm_nonneg _)) τ.im_pos.le
    _ = 2 * (1 / ((γ • τ).im * τ.im)) * (‖ξ.toFun I‖ / (absNorm I : ℝ)^2) := by ring
    _ ≤ _ := by rw [hpow]; gcongr


private theorem strip_bound (γ : SL(2, ℤ)) (M : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ τ : ℍ, |τ.re| ≤ M → 1 ≤ τ.im → 1 / ((γ • τ).im * τ.im) ≤ C := by
  let c : ℂ := γ 1 0
  let d : ℂ := γ 1 1
  let A := ‖c‖ * (M + 1 : ℝ) + ‖d‖
  refine ⟨A ^ 2, sq_nonneg _, fun τ hx hy ↦ ?_⟩
  have ht : ‖(τ : ℂ)‖ ≤ (M + 1 : ℝ) * τ.im := by
    refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
    change |τ.re| + |τ.im| ≤ _
    rw [abs_of_pos τ.im_pos]
    nlinarith [Nat.cast_nonneg (α := ℝ) M]
  have hb : ‖c * (τ : ℂ) + d‖ ≤ A * τ.im := by
    calc
      _ ≤ ‖c * (τ : ℂ)‖ + ‖d‖ := norm_add_le _ _
      _ ≤ ‖c‖ * ((M + 1 : ℝ) * τ.im) + ‖d‖ * τ.im := by
        rw [norm_mul]
        exact add_le_add (mul_le_mul_of_nonneg_left ht (norm_nonneg _))
          (le_mul_of_one_le_right (norm_nonneg _) hy)
      _ = _ := by dsimp [A]; ring
  have hne : c * (τ : ℂ) + d ≠ 0 := by
    rw [show c * (τ : ℂ) + d = denom (mapGL ℝ γ) τ from (ModularGroup.denom_apply γ τ).symm]
    exact denom_ne_zero _ _
  rw [ModularGroup.im_smul_eq_div_normSq, ModularGroup.denom_apply, Complex.normSq_eq_norm_sq]
  change 1 / (τ.im / ‖c * (τ : ℂ) + d‖ ^ 2 * τ.im) ≤ A ^ 2
  have he := pow_le_pow_left₀ (norm_nonneg _) hb 2
  rw [mul_pow] at he
  field_simp
  nlinarith

private theorem summable_majorant (K : Type) [Field K] [NumberField K] (C : ℝ) :
    Summable fun I : Ideal (𝓞 K) ↦ 2 * C * (absNorm I : ℝ) ^ (-(3 / 2 : ℝ)) := by
  let t (I : Ideal (𝓞 K)) := 2 * C * (absNorm I : ℝ) ^ (-(3 / 2 : ℝ))
  have hs : Summable fun I : (Ideal (𝓞 K))⁰ ↦ t I :=
    ((summable_absNorm_rpow_ideal_iff (K := K) (s := 3/2)).mpr (by norm_num)).mul_left _
  have h' := (summable_subtype_iff_indicator (f := t)
    (s := (↑((Ideal (𝓞 K))⁰) : Set (Ideal (𝓞 K))))).mp hs
  refine h'.congr fun I ↦ ?_
  by_cases hI : I = ⊥
  · subst I
    norm_num [Set.indicator, t, Real.zero_rpow]
  · exact Set.indicator_of_mem (mem_nonZeroDivisors_of_ne_zero hI) t

/-- At every cusp the slashed function goes to zero on bounded vertical
strips, without a modular transformation assumption. -/
theorem tendsto_thetaFunction_slash_strip (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hf : f ≠ ⊥)
    (γ : SL(2, ℤ)) (B : ℕ) (u : ℍ → ℍ) (hu : ∀ τ, |(u τ).re| ≤ B)
    (hv : ∀ τ, (u τ).im = τ.im) :
    Tendsto (fun τ ↦ (thetaFunction ξ ∣[(2 : ℤ)] γ) (u τ)) atImInfty (𝓝 0) := by
  obtain ⟨C,hC,hb⟩ := strip_bound γ B
  have ht : Tendsto (fun τ : ℍ ↦ τ.im) atImInfty atTop := tendsto_comap
  have hlim (I : Ideal (𝓞 K)) : Tendsto (fun τ ↦ thetaTerm ξ γ (u τ) I) atImInfty (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _)
      (Eventually.of_forall fun τ ↦ ?_) (ht.const_div_atTop (‖ξ.toFun I‖ / absNorm I))
    simpa only [hv] using thetaTerm_decay ξ γ (u τ) I
  have hh : ∀ᶠ τ in atImInfty, ∀ I : Ideal (𝓞 K),
      ‖thetaTerm ξ γ (u τ) I‖ ≤ 2 * C * (absNorm I : ℝ) ^ (-(3 / 2 : ℝ)) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1)] with τ hτ I
    exact thetaTerm_bound hK hd ξ hf γ (u τ) hC (hb _ (hu τ) (by rwa [hv])) I
  simpa only [thetaTerm_sum, tsum_zero] using tendsto_tsum_of_dominated_convergence
    (f := fun τ I ↦ thetaTerm ξ γ (u τ) I) (g := fun _ ↦ 0)
    (summable_majorant K C) hlim hh

/-- The transformation law for the explicit sum is the remaining analytic task. -/
def ThetaTransforms (ξ : HeckeChar K σ f) (M : ℕ) : Prop :=
  ∀ γ ∈ Gamma1 M, thetaFunction ξ ∣[(2 : ℤ)] γ = thetaFunction ξ

/-- Every slashed sum is periodic under the sole transformation hypothesis.
Choose a representative in a bounded strip without changing the value. -/
private theorem reduce_strip (ξ : HeckeChar K σ f) (h : ThetaTransforms ξ M) (γ : SL(2, ℤ))
    (τ : ℍ) : ∃ z : ℍ, |z.re| ≤ M ∧ z.im = τ.im ∧
      (thetaFunction ξ ∣[(2 : ℤ)] γ) z = (thetaFunction ξ ∣[(2 : ℤ)] γ) τ := by
  obtain ⟨m,⟨hm,hm'⟩,-⟩ := existsUnique_add_zsmul_mem_Ico
    (Nat.cast_pos.mpr (NeZero.pos M) : (0 : ℝ) < M) τ.re 0
  let j := m * (M : ℤ)
  refine ⟨(j : ℝ) +ᵥ τ, ?_, vadd_im _ _, ?_⟩
  · rw [vadd_re, add_comm, show (j : ℝ) = m • (M : ℝ) by simp [j,zsmul_eq_mul], abs_of_nonneg hm]
    simpa only [zero_add] using hm'.le
  · have hT : ModularGroup.T ^ j ∈ Gamma M := by
      simpa only [Int.natAbs_natCast] using ModularGroup_T_pow_mem_Gamma M j (dvd_mul_left _ _)
    have hγ := Gamma_le_Gamma1 M ((Gamma_normal M).conj_mem _ hT γ)
    rw [← TauCeti.ModularForm.slash_T_zpow_apply 2 j (thetaFunction ξ ∣[(2 : ℤ)] γ) τ, ← SlashAction.slash_mul,
      show γ * ModularGroup.T ^ j = γ * ModularGroup.T ^ j * γ⁻¹ * γ by group,
      SlashAction.slash_mul, h _ hγ]

/-- At weight two, every cusp condition follows from the transformation
law of the theta sum. -/
theorem thetaFunction_zero_at_cusps (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hf : f ≠ ⊥)
    (h : ThetaTransforms ξ M) (γ : SL(2, ℤ)) :
    IsZeroAtImInfty (thetaFunction ξ ∣[(2 : ℤ)] γ) := by
  choose u hu hv he using reduce_strip ξ h γ
  have ht := tendsto_thetaFunction_slash_strip hK hd ξ hf γ M u hu hv
  simp only [he] at ht
  exact ht


/-- For a fixed character and level the sole analytic question is the
weight-two transformation law on Γ₁. -/
theorem thetaTransforms_iff_cuspForm (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) :
    ThetaTransforms ξ M ↔
      ∃ F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2,
        ∀ n : ℕ+, (qExpansion 1 F).coeff n = thetaCoeff ξ n := by
  constructor
  · intro h
    let F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2 :=
      { toFun := thetaFunction ξ
        slash_action_eq' := by
          rintro _ ⟨γ,hγ,rfl⟩
          rw [← Matrix.SpecialLinearGroup.coe_GL_eq_mapGL, ← ModularForm.SL_slash]
          exact h γ hγ
        holo' := mdiff_thetaFunction hK hd ξ hf
        zero_at_cusps' := fun {c} hc ↦ by
          rw [OnePoint.isZeroAt_iff_forall_SL2Z (hc.mono (Subgroup.map_le_range _ _))]
          exact fun γ _ ↦ thetaFunction_zero_at_cusps hK hd ξ hf h γ }
    exact ⟨F,fun n ↦ qExpansion_coeff_thetaFunction hK hd ξ hf (F := F) rfl n⟩
  · rintro ⟨F,hF⟩
    have hΓ := one_mem_strictPeriods_Gamma1_map M
    have hc (n : ℕ) : (qExpansion 1 F).coeff n = thetaCoeff ξ n := by
      by_cases hn : n = 0
      · subst n
        rw [CuspFormClass.qExpansion_coeff_zero F one_pos hΓ]
        unfold thetaCoeff
        simp_rw [Ideal.absNorm_eq_zero_iff]
        rw [finsum_cond_eq_left, ξ.map_bot]
      · exact hF ⟨n,Nat.pos_of_ne_zero hn⟩
    have he : ⇑F = thetaFunction ξ := by
      funext τ
      have hh := ModularForm.hasSum_qExpansion F one_pos hΓ τ
      simp only [hc] at hh
      exact hh.unique (hasSum_thetaCoeff hK hd ξ hf (by simpa using norm_qParam_lt_one 1 τ))
    intro γ hγ
    rw [← he, ModularForm.SL_slash, Matrix.SpecialLinearGroup.coe_GL_eq_mapGL]
    exact F.slash_action_eq' _ (Subgroup.mem_map_of_mem _ hγ)

/-- Transformation of the explicit, convergent sums at the predicted levels. -/
def ThetaTransformationLaw : Prop :=
  ∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
    Module.finrank ℚ K = 2 → discr K = -(D : ℤ) →
    ∀ x : PrimChar K σ, x.1 ≠ ⊥ → ThetaTransforms x.2.val (D * absNorm x.1)

theorem thetaTransformationLaw_iff_cuspForms : ThetaTransformationLaw ↔ ThetaCuspForms := by
  constructor
  · intro h L _ _ τ d hL hd x N hN
    have hx : x.1 ≠ ⊥ := by
      intro hz
      exact N.property.ne' (by change (N : ℕ) = 0; rw [hN,hz,absNorm_bot,mul_zero])
    apply (thetaTransforms_iff_cuspForm hL hd x.2.val hx).mp
    rw [hN]
    exact h L τ d hL hd x hx
  · intro h L _ _ τ d hL hd x hx
    have hn : d ≠ 0 := by
      intro e
      exact NumberField.discr_ne_zero L (by simp [hd,e])
    let N : ℕ+ := ⟨d * absNorm x.1,Nat.pos_of_ne_zero
      (mul_ne_zero hn (absNorm_eq_zero_iff.not.mpr hx))⟩
    exact (thetaTransforms_iff_cuspForm (M := N) hL hd x.2.val hx).mpr (h L τ d hL hd x N rfl)

/-- **Proposition 6.1** reduces exactly to the transformation law for the
analytic series and the converse bound on the modulus. -/
theorem heckeRibet_iff_transformation_and_modulus :
    (∀ (K : Type) [Field K] [NumberField K] (σ : K →+* ℂ) (D : ℕ),
      Module.finrank ℚ K = 2 → discr K = -(D : ℤ) → HeckeRibet K σ D) ↔
      ThetaTransformationLaw ∧ RibetModulus := by
  rw [heckeRibet_iff_cuspForms_and_modulus, thetaTransformationLaw_iff_cuspForms]

/-- The transformation law and converse bound suffice for the actual CM count. -/
theorem ribetHeckeCount_of_transformation (ht : ThetaTransformationLaw) (hr : RibetModulus) :
    DimensionBridge.RibetHeckeCount :=
  ribetHeckeCount_of_cuspForms (thetaTransformationLaw_iff_cuspForms.mp ht) hr

end

end Paper60.CMBridgeWork.IdealCharacters
