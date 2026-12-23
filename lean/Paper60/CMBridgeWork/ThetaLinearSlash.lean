/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for degree-one harmonic weights on complex lattices in Paper 60.
-/
import Paper60.CMBridgeWork.ThetaLinear
import TauCeti.Analysis.Complex.UpperHalfPlane.MoebiusAction
import TauCeti.NumberTheory.ModularForms.CongruenceSubgroups.PositiveOdd.Slash
import TauCeti.Algebra.Module.ZLattice.Milgram

/-! # The weight-two transformation law on a binary lattice

We adapt the coset splitting of Tau Ceti's `ThetaSeries.CosetSplitting`.
In the dual series only vectors in `-aγ + L` survive. The linear weight
makes the change from `-aγ` to `aγ` contribute a minus sign. This turns
the scalar from the Fourier transform into the same normalized Gauss
sum as in rank two with constant weights.
-/

open Complex ZLattice ZLattice.IsEven
open UpperHalfPlane (coe_vadd)
open scoped Pointwise Real RealInnerProductSpace ModularForm UpperHalfPlane MatrixGroups

namespace Paper60.CMBridgeWork.IdealCharacters.ThetaClasses

noncomputable section

variable {L : Submodule ℤ ℂ} (hL : ZLattice.IsEven L)
include hL

private theorem phase_eq_sum_gaussTerm (A : SL(2, ℤ)) {c : ℕ}
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (γ : dual L) (τ σ : ℍ)
    (hσ : σ = ((A 1 1 : ℝ) / c) +ᵥ τ) (m : dual L) :
    cexp (2 * π * I * (((A 0 0 * ‖(γ : ℂ)‖ ^ 2 / 2 + ⟪(γ : ℂ), (m : ℂ)⟫) / c : ℝ) : ℂ)) *
        gaussSumTwisted L hL (A 0 0) c (A 0 0 • γ + m) *
        cexp (2 * π * I * ((A 1 1 * ‖(m : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * τ) =
      ∑ y : L ⧸ ((c : ℝ) • L).submoduleOf L,
        cexp (2 * π * I * ((A 0 0 * ‖(γ : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          gaussTerm L hL (A 0 0) c (A 0 0 • γ) y *
          (cexp (2 * π * I * ⟪(c : ℝ)⁻¹ • ((γ : ℂ) + (Quotient.out y : L)), (m : ℂ)⟫) *
            cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * σ)) := by
  rw [gaussSumTwisted_def, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
  refine Finset.sum_congr rfl fun y _ => ?_
  generalize hv : Quotient.out y = v
  rw [← Submodule.Quotient.mk_out y, hv, gaussTerm_mk, gaussTerm_mk, Submodule.coe_add,
    inner_add_right, hσ, coe_vadd, inner_smul_left, inner_add_left, conj_trivial]
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  field_simp
  ring

private theorem term_eq_sum_gaussTerm (A : SL(2, ℤ)) {c : ℕ}
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (γ : dual L) (τ σ : ℍ)
    (hσ : σ = ((A 1 1 : ℝ) / c) +ᵥ τ) (m : dual L) :
    cexp (2 * π * I * (((A 0 0 * ‖(γ : ℂ)‖ ^ 2 / 2 + ⟪(γ : ℂ), (m : ℂ)⟫) / c : ℝ) : ℂ)) *
        gaussSumTwisted L hL (A 0 0) c (A 0 0 • γ + m) *
        cexp (2 * π * I * ((A 1 1 * ‖(m : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * τ) * (m : ℂ) =
      ∑ y : L ⧸ ((c : ℝ) • L).submoduleOf L,
        cexp (2 * π * I * ((A 0 0 * ‖(γ : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
          gaussTerm L hL (A 0 0) c (A 0 0 • γ) y *
          (cexp (2 * π * I * ⟪(c : ℝ)⁻¹ • ((γ : ℂ) + (Quotient.out y : L)), (m : ℂ)⟫) *
            (cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * σ) * (m : ℂ))) := by
  rw [phase_eq_sum_gaussTerm hL A γ τ σ hσ, Finset.sum_mul]
  exact Finset.sum_congr rfl fun _ _ ↦ by ring

variable [DiscreteTopology L] [IsZLattice ℝ L]

/-- Splitting and Poisson summation at the cusp given by the first column of `A`. -/
theorem linearTheta_smul_eq_tsum_gaussSumTwisted (A : SL(2, ℤ))
    {c : ℕ} [NeZero c] [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (hc : A 1 0 = c)
    (γ : dual L) (τ : ℍ) :
    linearTheta L γ (A • τ) = (covolume L : ℂ)⁻¹ * (I * (c * τ + A 1 1) ^ 2 / c) *
      ∑' m : dual L,
        cexp (2 * π * I * (((A 0 0 * ‖(γ : ℂ)‖ ^ 2 / 2 + ⟪(γ : ℂ), (m : ℂ)⟫) / c : ℝ) : ℂ)) *
          gaussSumTwisted L hL (A 0 0) c (A 0 0 • γ + m) *
          cexp (2 * π * I * ((A 1 1 * ‖(m : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
            cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * τ) * (m : ℂ) := by
  have hc0 : c ≠ 0 := NeZero.ne c
  have hcR : (c : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hc0
  set σ : ℍ := ((A 1 1 : ℝ) / c) +ᵥ τ with hσ
  set τ' : ℍ := (⟨((c : ℝ) ^ 2)⁻¹, inv_pos.mpr (sq_pos_of_ne_zero hcR)⟩ : {r : ℝ // 0 < r}) •
    (ModularGroup.S • σ) with hτ'
  -- Since `c² • A τ = a c +ᵥ S σ`, the point `A τ` is the translate by `a / c` of `c⁻² • S σ`.
  have hAτ : A • τ = ((A 0 0 : ℝ) / c) +ᵥ τ' := by
    have hA := congrArg UpperHalfPlane.coe
      (ModularGroup.sq_smul_smul_eq_vadd_S_smul_vadd A (by rw [hc]; exact_mod_cast hc0) τ)
    simp only [hc, Int.cast_natCast, UpperHalfPlane.coe_pos_real_smul, coe_vadd,
      Complex.real_smul] at hA
    rw [UpperHalfPlane.ext_iff, coe_vadd, hτ', UpperHalfPlane.coe_pos_real_smul, Complex.real_smul]
    push_cast at hA ⊢
    field_simp
    linear_combination hA
  -- Rescaling each class `x + c L` onto `x / c + L` takes `c⁻² • S σ` back to `S σ`.
  have hclass (v : ℂ) : linearTheta ((c : ℝ) • L) v τ' =
      (c : ℂ) * linearTheta L ((c : ℝ)⁻¹ • v) (ModularGroup.S • σ) := by
    conv_lhs => rw [← smul_inv_smul₀ hcR v]
    rw [linearTheta_smul L hcR]
    push_cast
    congr 2
    rw [UpperHalfPlane.ext_iff, UpperHalfPlane.coe_pos_real_smul, hτ',
      UpperHalfPlane.coe_pos_real_smul, smul_smul, mul_inv_cancel₀ (pow_ne_zero 2 hcR), one_smul]
  -- The dual series of each class converges, since the additional phases have norm one.
  have hsum (v : ℂ) : Summable fun m : dual L =>
      cexp (2 * π * I * ⟪v, (m : ℂ)⟫) * (cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * σ) * (m : ℂ)) := by
    have hs : Summable fun m : dual L ↦ cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * σ) * (m : ℂ) := by
      simpa only [zero_add] using summable_linearTheta (dual L) 0 σ
    refine hs.norm.of_norm_bounded fun m => ?_
    rw [norm_mul, norm_exp_two_pi_mul_I_mul_ofReal, one_mul]
  have hfac : (c : ℂ) * (I * (σ : ℂ) ^ 2) = I * (c * τ + A 1 1) ^ 2 / c := by
    rw [hσ, coe_vadd]
    push_cast
    field_simp
    ring
  -- Termwise, the twisted Gauss sum at `a γ + m` collects the Gauss factors of the classes.
  have hterm := term_eq_sum_gaussTerm hL A γ τ σ hσ
  rw [hAτ, linearTheta_vadd_eq_sum hL]
  simp_rw [hclass, linearTheta_S_smul L, hterm,
    Summable.tsum_finsetSum fun _ _ => (hsum _).mul_left _, ← hfac, tsum_mul_left, Finset.mul_sum]
  -- `linearTheta_vadd_eq_sum` sums over its own `Fintype` instance on `L / c L`.
  refine Finset.sum_congr (by congr; exact Subsingleton.elim _ _) fun y _ => ?_
  ring

set_option maxHeartbeats 1400000 in
private theorem tsum_gaussSumTwisted_coset_eq (A : SL(2, ℤ)) {c : ℕ} [NeZero c]
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (hc : A 1 0 = c) (hN : level L ∣ c)
    (γ : dual L) (τ : ℍ) :
    ∑' m : dual L,
      cexp (2 * π * I * (((A 0 0 * ‖(γ : ℂ)‖ ^ 2 / 2 + ⟪(γ : ℂ), (m : ℂ)⟫) / c : ℝ) : ℂ)) *
          gaussSumTwisted L hL (A 0 0) c (A 0 0 • γ + m) *
          cexp (2 * π * I * ((A 1 1 * ‖(m : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) *
            cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * τ) * (m : ℂ) =
      gaussSum L hL (A 0 0) c * cexp (2 * π * I * ((A 0 0 * A 0 1 * ‖(γ : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) *
        linearTheta L (-(A 0 0 • (γ : ℂ))) τ := by
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  have hdet : A 0 0 * A 1 1 - A 0 1 * c = 1 := by
    have h := A.det_coe
    rwa [Matrix.det_fin_two, hc] at h
  have had : A 0 0 * A 1 1 ≡ 1 [ZMOD c] :=
    Int.modEq_iff_dvd.mpr ⟨-A 0 1, by linear_combination -hdet⟩
  have hLd : L ≤ dual L := isIntegral_iff_le_dual.mp hL.isIntegral
  -- The classes `m ∈ -a γ + L` are the image of `ℓ ↦ ℓ - a γ`.
  let f : L → dual L := fun ℓ => Submodule.inclusion hLd ℓ - A 0 0 • γ
  have hf : Function.Injective f := fun ℓ₁ ℓ₂ h =>
    Submodule.inclusion_injective hLd (sub_left_injective h)
  rw [← hf.tsum_eq, linearTheta, ← tsum_mul_left]
  · refine tsum_congr fun ℓ => ?_
    have hfℓ : A 0 0 • γ + f ℓ = Submodule.inclusion hLd ℓ := add_sub_cancel _ _
    have hfℓℂ : ((f ℓ : dual L) : ℂ) = -(A 0 0 • (γ : ℂ)) + ℓ := by
      simp [f, neg_add_eq_sub]
    obtain ⟨i, hi⟩ := mem_dual.mp γ.property _ ℓ.property
    obtain ⟨j, hj⟩ := isEven_iff.mp hL _ ℓ.property
    rw [hfℓ, gaussSumTwisted_eq_of_mem hL had ℓ.property, hfℓℂ]
    simp only [Submodule.coe_inclusion]
    -- The three Gauss factors combine to `e(a b ‖γ‖² / 2 - b ⟪γ, ℓ⟫ - b d ‖ℓ‖² / 2)`.
    have h1 : cexp (2 * π * I * ((((A 0 0 : ℝ) * ‖(γ : ℂ)‖ ^ 2 / 2 +
          ⟪(γ : ℂ), -(A 0 0 • (γ : ℂ)) + ℓ⟫) / c : ℝ) : ℂ)) *
        cexp (-(2 * π * I * ((A 0 0 * A 1 1 ^ 2 * ‖(ℓ : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ))) *
        cexp (2 * π * I * ((A 1 1 * ‖-(A 0 0 • (γ : ℂ)) + ℓ‖ ^ 2 / (2 * c) : ℝ) : ℂ)) =
        cexp (2 * π * I * ((A 0 0 * A 0 1 * ‖(γ : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) := by
      rw [← exp_add, ← exp_add, Complex.exp_eq_exp_iff_exists_int]
      refine ⟨-(A 0 1 * i + A 0 1 * A 1 1 * j), ?_⟩
      simp only [← Int.cast_smul_eq_zsmul ℝ, inner_add_right, inner_neg_right,
        inner_smul_right, real_inner_self_eq_norm_sq, norm_add_sq_real, norm_neg, norm_smul,
        inner_neg_left, inner_smul_left, conj_trivial, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hi, hj]
      push_cast
      -- The difference of the two sides is `π i (a d - b c - 1) (a ‖γ‖² - 2 i - 2 d j) / c`.
      linear_combination (norm := (field_simp; ring))
        (π * I * (A 0 0 * ‖(γ : ℂ)‖ ^ 2 - 2 * i - 2 * A 1 1 * j) / c) *
          (by exact_mod_cast hdet : (A 0 0 : ℂ) * A 1 1 - A 0 1 * c = 1)
    linear_combination (gaussSum L hL (A 0 0) c *
      cexp (π * I * (‖-(A 0 0 • (γ : ℂ)) + ℓ‖ ^ 2 : ℝ) * τ) * (-(A 0 0 • (γ : ℂ)) + ℓ)) * h1
  · intro m hm
    by_contra h
    apply Function.mem_support.mp hm
    rw [gaussSumTwisted_eq_zero hL _ hN fun hmL => h ⟨⟨_, hmL⟩, ?_⟩, mul_zero, zero_mul,
      zero_mul, zero_mul]
    ext
    simp [f]

/-- Slash action at a matrix with positive lower-left entry divisible by the level. -/
theorem linearTheta_slash_eq_gaussSum_smul (A : SL(2, ℤ)) {c : ℕ}
    [NeZero c] [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (hc : A 1 0 = c)
    (hN : level L ∣ c) (γ : dual L) :
    linearTheta L γ ∣[(2 : ℤ)] A =
      ((-I) * (c : ℂ)⁻¹ * (covolume L : ℂ)⁻¹ * gaussSum L hL (A 0 0) c *
        cexp (2 * π * I * ((A 0 0 * A 0 1 * ‖(γ : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ))) •
        linearTheta L (A 0 0 • (γ : ℂ)) := by
  have hc' : (c : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne c)
  funext τ
  have hden : (c : ℂ) * τ + A 1 1 ≠ 0 := by
    simpa [ModularGroup.denom_apply, hc] using UpperHalfPlane.denom_ne_zero A τ
  rw [ModularForm.SL_slash_apply, linearTheta_smul_eq_tsum_gaussSumTwisted hL A hc,
    tsum_gaussSumTwisted_coset_eq hL A hc hN, linearTheta_neg,
    ModularGroup.denom_apply, hc, Pi.smul_apply, smul_eq_mul, zpow_neg,
    show (2 : ℤ) = ((2 : ℕ) : ℤ) from rfl, zpow_natCast]
  push_cast
  field_simp

theorem linearTheta_slash_eq_gaussSum_smul_of_mem_Gamma
    {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma (level L)) {c : ℕ} [NeZero c]
    [Fintype (L ⧸ ((c : ℝ) • L).submoduleOf L)] (hc : A 1 0 = c) (γ : dual L) :
    linearTheta L γ ∣[(2 : ℤ)] A =
      ((-I) * (c : ℂ)⁻¹ * (covolume L : ℂ)⁻¹ * gaussSum L hL (A 0 0) c) •
        linearTheta L γ := by
  obtain ⟨ha, hb, hc0, -⟩ := CongruenceSubgroup.Gamma_mem.mp hA
  obtain ⟨t, ht⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub 1 (A 0 0) (level L)).mp
    (by simpa using ha.symm)
  obtain ⟨s, hs⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hb
  have hN : level L ∣ c := by
    rw [hc] at hc0
    exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hc0
  rw [linearTheta_slash_eq_gaussSum_smul hL A hc hN γ]
  -- `a γ - γ = t (N γ) ∈ L` and `a b ‖γ‖² / 2 = a s (N ‖γ‖² / 2) ∈ ℤ`.
  have hθ : linearTheta L (A 0 0 • (γ : ℂ)) = linearTheta L γ := by
    refine linearTheta_eq_of_sub_mem L ?_
    have h : A 0 0 • (γ : ℂ) - γ = t • (level L • (γ : ℂ)) := by
      rw [show A 0 0 = 1 + level L * t by linear_combination ht, add_smul, one_smul,
        add_sub_cancel_left, mul_comm, mul_smul, natCast_zsmul]
    rw [h]
    exact L.smul_mem t (level_nsmul_mem γ.property)
  obtain ⟨n, hn⟩ := exists_level_mul_norm_sq_eq γ.property
  have he : cexp (2 * π * I * ((A 0 0 * A 0 1 * ‖(γ : ℂ)‖ ^ 2 / 2 : ℝ) : ℂ)) = 1 := by
    rw [Complex.exp_eq_one_iff]
    refine ⟨A 0 0 * s * n, ?_⟩
    rw [hs]
    push_cast
    linear_combination (π * I * A 0 0 * s) * (by exact_mod_cast hn :
      (level L : ℂ) * (‖(γ : ℂ)‖ : ℂ) ^ 2 = 2 * n)
  rw [hθ, he, mul_one]

omit [DiscreteTopology L] [IsZLattice ℝ L] in
theorem linearTheta_slash_T_zpow_level {γ : ℂ} (hγ : γ ∈ dual L) :
    linearTheta L γ ∣[(2 : ℤ)] (ModularGroup.T ^ (level L : ℤ)) = linearTheta L γ := by
  funext τ
  rw [TauCeti.ModularForm.slash_T_zpow_apply, Int.cast_natCast]
  exact linearTheta_vadd_eq_self L γ (fun _ hv ↦
    hL.exists_natCast_mul_norm_add_sq_eq hγ (exists_level_mul_norm_sq_eq hγ) hv) τ

/-- Linear harmonic theta transforms in weight two on the principal congruence subgroup
at the lattice level, for every dual translate. -/
theorem linearTheta_slash_of_mem_Gamma
    {γ : ℂ} (hγ : γ ∈ dual L) {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma (level L)) :
    linearTheta L γ ∣[(2 : ℤ)] A = linearTheta L γ := by
  have hk : Module.finrank ℝ ℂ = 2 * 1 := Complex.finrank_real_complex
  apply TauCeti.ModularForm.slash_eq_self_of_mem_Gamma_of_pos_odd
    (linearTheta_slash_T_zpow_level hL hγ) ?_ ?_ hA
  · intro _
    norm_num
  · intro B hB hc ha hao
    obtain ⟨a, haeq⟩ := Int.eq_ofNat_of_zero_le ha.le
    obtain ⟨c, hceq⟩ := Int.eq_ofNat_of_zero_le hc.le
    have : NeZero c := ⟨by omega⟩
    have haodd : Odd a := by rw [haeq] at hao; exact_mod_cast hao
    have hN : level L ∣ c := by
      have h := (CongruenceSubgroup.Gamma_mem.mp hB).2.2.1
      rw [hceq] at h
      exact_mod_cast (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp h
    have hmod : a ≡ 1 [MOD level L] := by
      have h := (CongruenceSubgroup.Gamma_mem.mp hB).1
      rw [haeq] at h
      exact (ZMod.natCast_eq_natCast_iff a 1 (level L)).mp (by simpa using h)
    have hcop : a.Coprime c := by
      have h := B.isCoprime_col 0
      rw [haeq, hceq] at h
      exact h.natCoprime
    have hg := hL.normalized_gaussSum_eq_jacobiSym hk haodd hN hcop
    rw [← signedDiscr_of_finrank_eq L hk, hL.jacobiSym_signedDiscr_eq_one hk haodd hmod] at hg
    simp only [pow_one] at hg
    rw [linearTheta_slash_eq_gaussSum_smul_of_mem_Gamma hL hB hceq ⟨γ, hγ⟩, haeq, hg,
      Int.cast_one, one_smul]

end
end Paper60.CMBridgeWork.IdealCharacters.ThetaClasses
