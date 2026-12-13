import Paper60.CMBridgeWork.ThetaForwardNew
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
import TauCeti.NumberTheory.ArithmeticDirichletSeries.Convergence

/-! # The analytic theta sum of an ideal character

The absolute value of every nonzero character value is the square root
of the ideal norm. The ideal sum converges on the open unit disk by
comparison with the Dedekind zeta series at 2. Grouping by absolute norm
recovers the coefficients used in the arithmetic proof.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti HeckeRing.GL2
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open scoped NumberField MatrixGroups ModularForm nonZeroDivisors Manifold

noncomputable section

variable {K : Type} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)}
variable {D M : ℕ}

/-- The nonzero values have the predicted absolute value for infinity type σ. -/
theorem norm_sq_heckeChar (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥)
    (I : Ideal (𝓞 K)) (h : ξ.toFun I ≠ 0) : ‖ξ.toFun I‖ ^ 2 = (absNorm I : ℝ) := by
  have hn := NumberField.discr_ne_zero K
  have : IsTotallyComplex K := IsTotallyComplex.of_discr_lt_zero (by omega) hK
  obtain ⟨m,a,hm,ha,he⟩ := power_generator ξ hf I h
  apply (pow_left_inj₀ (by positivity) (by positivity) hm.ne').mp
  rw [← pow_mul, mul_comm 2, pow_mul, ← norm_pow, he,
    ← TauCeti.NumberField.abs_norm_eq_norm_sq_of_finrank_eq_two hK,
    ← Nat.cast_pow, ← map_pow, ha, Ideal.absNorm_span_singleton,
    ← Algebra.coe_norm_int, Rat.cast_intCast, Nat.cast_natAbs, Int.cast_abs]

/-- The actual series over integral ideals, with the value zero on the
zero ideal and on ideals not coprime to the modulus. -/
def thetaIdealSum (ξ : HeckeChar K σ f) (q : ℂ) : ℂ :=
  ∑' I : Ideal (𝓞 K), ξ.toFun I * q ^ absNorm I

/-- Absolute convergence on the open unit disk. The comparison is
`‖ξ(I) q^n‖ ≤ n ‖q‖^n ≤ C n⁻²` for `n = absNorm I > 0`. -/
theorem summable_thetaIdealSum (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable fun I : Ideal (𝓞 K) ↦ ξ.toFun I * q ^ absNorm I := by
  let C := ∑' n : ℕ, ‖(n : ℂ) ^ 3 * q ^ n‖
  have hb (n : ℕ) : (n : ℝ) ^ 3 * ‖q‖ ^ n ≤ C := by
    simpa only [C, norm_mul, norm_pow, Complex.norm_natCast] using
      (summable_norm_pow_mul_geometric_of_norm_lt_one 3 hq).le_tsum n (fun _ _ ↦ norm_nonneg _)
  let t (I : Ideal (𝓞 K)) := ξ.toFun I * q ^ absNorm I
  have ht : Summable fun I : (Ideal (𝓞 K))⁰ ↦ t I := by
    apply Summable.of_norm_bounded
      ((summable_absNorm_rpow_ideal_iff (K := K) (s := 2) |>.mpr one_lt_two).mul_left C)
    intro I
    have hI : I.val ≠ ⊥ := nonZeroDivisors.ne_zero I.property
    have hpos : 1 ≤ (absNorm I.val : ℝ) := by
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr (absNorm_eq_zero_iff.not.mpr hI)
    have hnorm : ‖ξ.toFun I.val‖ ≤ (absNorm I.val : ℝ) := by
      by_cases hz : ξ.toFun I.val = 0
      · rw [hz,norm_zero]
        positivity
      have hh := norm_sq_heckeChar hK hd ξ hf I.val hz
      nlinarith
    have hn : 0 < (absNorm I.val : ℝ) := lt_of_lt_of_le zero_lt_one hpos
    dsimp only [t]
    rw [norm_mul, norm_pow, Real.rpow_neg hn.le, Real.rpow_two, ← div_eq_mul_inv]
    apply (mul_le_mul_of_nonneg_right hnorm (by positivity)).trans
    rw [le_div_iff₀ (by positivity)]
    convert hb (absNorm I.val) using 1
    ring
  have h' := (summable_subtype_iff_indicator (f := t)
    (s := (↑((Ideal (𝓞 K))⁰) : Set (Ideal (𝓞 K))))).mp ht
  refine h'.congr fun I ↦ ?_
  by_cases hI : I = ⊥
  · subst I
    simp [Set.indicator, t, ξ.map_bot]
  · exact Set.indicator_of_mem (mem_nonZeroDivisors_of_ne_zero hI) t

/-- Regrouping the ideal sum by absolute norm gives the theta coefficients. -/
theorem hasSum_thetaCoeff (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) {q : ℂ} (hq : ‖q‖ < 1) :
    HasSum (fun n : ℕ ↦ thetaCoeff ξ n * q ^ n) (thetaIdealSum ξ q) := by
  have hs := (summable_thetaIdealSum hK hd ξ hf hq).hasSum.tsum_fiberwise
    (absNorm : Ideal (𝓞 K) → ℕ)
  refine hs.congr_fun fun n ↦ ?_
  symm
  change ∑' I : {I : Ideal (𝓞 K) // absNorm I = n}, ξ.toFun I * q ^ absNorm I.val =
    thetaCoeff ξ n * q ^ n
  let : Fintype {I : Ideal (𝓞 K) // absNorm I = n} :=
    (Ring.HasFiniteQuotients.finite_absNorm_eq n).fintype
  have e : thetaCoeff ξ n = ∑ᶠ I : {I : Ideal (𝓞 K) // absNorm I = n}, ξ.toFun I :=
    (finsum_subtype_eq_finsum_cond (f := ξ.toFun) (fun I ↦ absNorm I = n)).symm
  rw [e, tsum_fintype, finsum_eq_sum_of_fintype, Finset.sum_mul]
  exact Finset.sum_congr rfl fun I _ ↦ by rw [I.property]

/-- The theta sum evaluated at the standard Fourier parameter. -/
def thetaFunction (ξ : HeckeChar K σ f) (τ : ℍ) : ℂ :=
  thetaIdealSum ξ (Function.Periodic.qParam 1 τ)

/-- A cusp form equal to the analytic theta sum has the required expansion,
including its constant coefficient. -/
theorem qExpansion_coeff_thetaFunction (hK : Module.finrank ℚ K = 2) (hd : discr K = -(D : ℤ))
    (ξ : HeckeChar K σ f) (hf : f ≠ ⊥)
    {F : CuspForm ((Gamma1 M).map (mapGL ℝ)) 2} (he : ⇑F = thetaFunction ξ) (n : ℕ) :
    (qExpansion 1 F).coeff n = thetaCoeff ξ n := by
  symm
  refine ModularFormClass.qExpansion_coeff_unique one_pos
    (TauCeti.one_mem_strictPeriods_Gamma1_map M) (f := F) (fun τ ↦ ?_) n
  rw [he]
  exact hasSum_thetaCoeff hK hd ξ hf (by simpa using norm_qParam_lt_one 1 τ)


/-- The theta sum is analytic on the entire open unit disk with this power series. -/
theorem thetaIdealSum_hasFPowerSeriesOnBall (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) :
    HasFPowerSeriesOnBall (thetaIdealSum ξ) (.ofScalars ℂ (thetaCoeff ξ)) 0 1 := by
  constructor
  · refine le_of_forall_lt_imp_le_of_dense fun r hr ↦ ?_
    lift r to NNReal using hr.ne_top
    apply FormalMultilinearSeries.le_radius_of_summable
    simpa [norm_mul, norm_pow] using
      (hasSum_thetaCoeff hK hd ξ hf (q := r) (by simpa using hr)).summable.norm
  · simp
  · intro y hy
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff] at hy
    simpa only [FormalMultilinearSeries.ofScalars_apply_eq, smul_eq_mul, zero_add] using
      hasSum_thetaCoeff hK hd ξ hf hy

/-- Holomorphy on the upper half-plane needs no transformation assumption. -/
theorem mdiff_thetaFunction (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) :
    MDiff (thetaFunction ξ) := by
  intro τ
  have hq : Function.Periodic.qParam 1 τ ∈ Metric.eball (0 : ℂ) 1 := by
    rw [← ENNReal.coe_one, Metric.eball_coe, NNReal.coe_one, mem_ball_zero_iff]
    simpa using norm_qParam_lt_one 1 τ
  have ha := (thetaIdealSum_hasFPowerSeriesOnBall hK hd ξ hf).analyticAt_of_mem hq
  exact ha.differentiableAt.mdifferentiableAt.comp τ
    ((Function.Periodic.differentiable_qParam.mdifferentiable.comp mdifferentiable_coe) τ)

/-- Vanishing at infinity follows from the coefficient at the zero ideal. -/
theorem thetaFunction_zero_at_infty (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hf : f ≠ ⊥) :
    IsZeroAtImInfty (thetaFunction ξ) := by
  have hz : thetaCoeff ξ 0 = 0 := by
    unfold thetaCoeff
    simp_rw [Ideal.absNorm_eq_zero_iff]
    rw [finsum_cond_eq_left, ξ.map_bot]
  have h := tendsto_atImInfty_of_hasSum_qExpansion (f := thetaFunction ξ) (c := thetaCoeff ξ)
    one_pos (fun τ ↦ hasSum_thetaCoeff hK hd ξ hf (by simpa using norm_qParam_lt_one 1 τ))
  rw [hz] at h
  exact h

end

end Paper60.CMBridgeWork.IdealCharacters
