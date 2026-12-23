/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Adapted for degree-one harmonic weights on complex lattices in Paper 60.
-/
import TauCeti.Analysis.SpecialFunctions.Gaussian.Harmonic
import TauCeti.Analysis.Fourier.Poisson.Lattice
import TauCeti.NumberTheory.ModularForms.ThetaSeries.GaussSum
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Asymptotics
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Functoriality
import TauCeti.NumberTheory.ModularForms.ThetaSeries.Translation

/-! # The binary theta series with a linear weight

This adapts the lattice, translation and inversion arguments of Tau Ceti's
`ModularForms.ThetaSeries` to the harmonic polynomial `z ↦ z`.
The series is odd in the translate. Poisson summation therefore contributes
`i τ²`, and rescaling a lattice by a real constant contributes one extra
factor of the constant.
-/

open Complex ZLattice
open UpperHalfPlane (coe_vadd modular_S_smul)
open scoped Pointwise Real RealInnerProductSpace FourierTransform ModularForm UpperHalfPlane

namespace Paper60.CMBridgeWork.IdealCharacters.ThetaClasses

noncomputable section

/-- Linear-weight theta series on a translate of a complex lattice. -/
def linearTheta (L : Submodule ℤ ℂ) (γ : ℂ) (τ : ℍ) : ℂ :=
  ∑' v : L, cexp (π * I * (‖γ + (v : ℂ)‖ ^ 2 : ℝ) * τ) * (γ + (v : ℂ))

variable (L : Submodule ℤ ℂ)

theorem linearTheta_eq_of_sub_mem {γ δ : ℂ} (h : γ - δ ∈ L) :
    linearTheta L γ = linearTheta L δ := by
  let t (τ : ℍ) (z : ℂ) := cexp (π * I * (‖z‖ ^ 2 : ℝ) * τ) * z
  funext τ
  change (∑' v : L, t τ (γ + (v : ℂ))) = ∑' v : L, t τ (δ + (v : ℂ))
  rw [← (Equiv.addLeft (⟨γ - δ,h⟩ : L)).tsum_eq (fun v : L ↦ t τ (δ + (v : ℂ)))]
  exact tsum_congr fun v ↦ by simp [← add_assoc]

theorem linearTheta_neg (γ : ℂ) (τ : ℍ) :
    linearTheta L (-γ) τ = -linearTheta L γ τ := by
  rw [linearTheta, linearTheta, ← tsum_neg,
    ← (Equiv.neg L).tsum_eq fun v : L =>
      cexp (π * I * (‖-γ + (v : ℂ)‖ ^ 2 : ℝ) * τ) * (-γ + (v : ℂ))]
  refine tsum_congr fun v => ?_
  rw [Equiv.neg_apply, Submodule.coe_neg, ← neg_add, norm_neg, mul_neg]

private theorem linearGaussian (τ : ℍ) (hb : 0 < (-(π * I * (τ : ℂ))).re) :
    (SchwartzMap.complexPowMulGaussian hb 1 : ℂ → ℂ) =
      fun z ↦ cexp (π * I * (‖z‖ ^ 2 : ℝ) * τ) * z := by
  funext z
  rw [SchwartzMap.complexPowMulGaussian_apply]
  push_cast
  ring_nf

theorem summable_linearTheta [DiscreteTopology L] (γ : ℂ) (τ : ℍ) :
    Summable fun v : L ↦ cexp (π * I * (‖γ + (v : ℂ)‖ ^ 2 : ℝ) * τ) * (γ + (v : ℂ)) := by
  have hb : 0 < (-(π * I * (τ : ℂ))).re := by simpa using mul_pos Real.pi_pos τ.im_pos
  simpa only [linearGaussian τ hb] using
    ZLattice.summable_poisson_left L (SchwartzMap.complexPowMulGaussian hb 1) γ

/-- Poisson inversion of the linear-weight series. -/
theorem linearTheta_S_smul [DiscreteTopology L] [IsZLattice ℝ L] (v : ℂ) (τ : ℍ) :
    linearTheta L v (ModularGroup.S • τ) = (covolume L : ℂ)⁻¹ * (I * (τ : ℂ) ^ 2) *
      ∑' m : dual L, cexp (2 * π * I * ⟪v, (m : ℂ)⟫) *
        (cexp (π * I * (‖(m : ℂ)‖ ^ 2 : ℝ) * τ) * (m : ℂ)) := by
  generalize hσ : ModularGroup.S • τ = σ
  have hστ : (σ : ℂ) = -(τ : ℂ)⁻¹ := by
    rw [← hσ, modular_S_smul]
    simp [inv_neg]
  have hb : 0 < (-(π * I * (σ : ℂ))).re := by simpa using mul_pos Real.pi_pos σ.im_pos
  have hF (m : ℂ) : 𝓕 (SchwartzMap.complexPowMulGaussian hb 1 : ℂ → ℂ) m =
      (I * (τ : ℂ) ^ 2) * (cexp (π * I * (‖m‖ ^ 2 : ℝ) * τ) * m) := by
    have hτ : (τ : ℂ) ≠ 0 := τ.ne_zero
    have hπ : (π : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hcoe : (SchwartzMap.complexPowMulGaussian hb 1 : ℂ → ℂ) =
        fun z ↦ z ^ 1 * cexp (-(-(π * I * (σ : ℂ))) * ‖z‖ ^ 2) :=
      funext (SchwartzMap.complexPowMulGaussian_apply hb 1)
    rw [hcoe, TauCeti.fourier_pow_mul_cexp_neg_mul_norm_sq hb, hστ]
    have he : -(π : ℂ) ^ 2 * ‖m‖ ^ 2 / (-(π * I * -(τ : ℂ)⁻¹)) =
        π * I * (‖m‖ ^ 2 : ℝ) * τ := by
      push_cast
      field_simp
      simp [I_sq]
    rw [he]
    norm_num
    field_simp
    simp [I_sq]
  calc
    linearTheta L v σ = ∑' ℓ : L, (SchwartzMap.complexPowMulGaussian hb 1 : ℂ → ℂ) (v + ℓ) := by rw [linearTheta, linearGaussian σ hb]
    _ = _ := by
      conv_rhs => rw [mul_assoc, ← tsum_mul_left]
      rw [SchwartzMap.tsum_eq_tsum_dual_fourier]
      congr 1
      exact tsum_congr fun m ↦ by rw [hF]; ring

theorem tsum_linearThetaTerm_fiber {M : Submodule ℤ ℂ} (hML : M ≤ L) (γ : ℂ)
    (y : L ⧸ M.submoduleOf L) (τ : ℍ) :
    ∑' b : (Submodule.Quotient.mk ⁻¹' {y} : Set L),
      cexp (π * I * (‖γ + ((b : L) : ℂ)‖ ^ 2 : ℝ) * τ) * (γ + ((b : L) : ℂ)) =
        linearTheta M (γ + (Quotient.out y : L)) τ := by
  -- The fiber is identified with the kernel `M.submoduleOf L`, and then with `M`.
  let f := (M.submoduleOf L).mkQ.toAddMonoidHom
  have hker (x : L) : x ∈ M.submoduleOf L ↔ x ∈ f.ker := by simp [f]
  have hset : f ⁻¹' {f (Quotient.out y)} = Submodule.Quotient.mk ⁻¹' {y} := by ext; simp [f]
  let e : M ≃ (Submodule.Quotient.mk ⁻¹' {y} : Set L) :=
    ((Submodule.submoduleOfEquivOfLe hML).toEquiv.symm.trans (Equiv.subtypeEquivRight hker)).trans
      ((f.fiberEquivKer (Quotient.out y)).symm.trans (Set.equivOfEq hset))
  -- `e v = out y + v`, by `AddMonoidHom.fiberEquivKer_symm_apply` and the definition of the
  -- inverse of `Submodule.submoduleOfEquivOfLe`.
  have he (v : M) : ((e v : L) : ℂ) = ((Quotient.out y : L) : ℂ) + v := by
    have hv : (((Submodule.submoduleOfEquivOfLe hML).symm v : L) : ℂ) = v := rfl
    simp [e, AddMonoidHom.fiberEquivKer_symm_apply, hv]
  rw [linearTheta, ← e.tsum_eq]
  exact tsum_congr fun v => by rw [he, add_assoc]

theorem hasSum_linearTheta_add_out [DiscreteTopology L] {M : Submodule ℤ ℂ} (hML : M ≤ L) (γ : ℂ) (τ : ℍ) :
    HasSum (fun y : L ⧸ M.submoduleOf L => linearTheta M (γ + ((Quotient.out y : L) : ℂ)) τ)
      (linearTheta L γ τ) := by
  rw [← funext (fun y ↦ tsum_linearThetaTerm_fiber L hML γ y τ), linearTheta]
  exact (summable_linearTheta L γ τ).hasSum.tsum_fiberwise _

theorem linearTheta_vadd_eq_mul (L : Submodule ℤ ℂ) (γ : ℂ) {t : ℝ}
    (h : ∀ v ∈ L, ∃ m : ℤ, (‖γ + v‖ ^ 2 - ‖γ‖ ^ 2) * t = 2 * m) (τ : ℍ) :
    linearTheta L γ (t +ᵥ τ) = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) * linearTheta L γ τ := by
  rw [linearTheta, linearTheta, ← tsum_mul_left]
  refine tsum_congr fun v ↦ ?_
  obtain ⟨m, hm⟩ := h v v.property
  have ht : cexp (π * I * (‖γ + (v : ℂ)‖ ^ 2 : ℝ) * t) = cexp (π * I * (‖γ‖ ^ 2 : ℝ) * t) := by
    simpa only [mul_assoc] using exp_pi_mul_I_mul_eq_of_sub_eq
      (a := ((‖γ + (v : ℂ)‖ ^ 2 : ℝ) : ℂ) * t) (b := ((‖γ‖ ^ 2 : ℝ) : ℂ) * t)
      (by rw [← sub_mul]; exact_mod_cast hm)
  rw [coe_vadd, mul_add _ (t : ℂ), exp_add, ht]
  ring

/-- If `h ‖γ + v‖²` is an even integer for every `v ∈ L`, then the theta series of `γ + L` has
period `h`. -/
theorem linearTheta_vadd_eq_self (L : Submodule ℤ ℂ) (γ : ℂ) {h : ℝ}
    (hnorm : ∀ v ∈ L, ∃ m : ℤ, h * ‖γ + v‖ ^ 2 = 2 * m) (τ : ℍ) :
    linearTheta L γ (h +ᵥ τ) = linearTheta L γ τ := by
  obtain ⟨n, hn⟩ := hnorm 0 (zero_mem L)
  rw [add_zero] at hn
  rw [linearTheta_vadd_eq_mul L γ (fun v hv ↦ ?_) τ]
  · have h1 : cexp (π * I * (‖γ‖ ^ 2 : ℝ) * h) = 1 := by
      simpa only [mul_zero, exp_zero, mul_assoc] using exp_pi_mul_I_mul_eq_of_sub_eq
        (a := ((‖γ‖ ^ 2 : ℝ) : ℂ) * h) (b := 0) (by rw [sub_zero, mul_comm]; exact_mod_cast hn)
    rw [h1, one_mul]
  · obtain ⟨m, hm⟩ := hnorm v hv
    exact ⟨m - n, by push_cast; linarith⟩

theorem linearTheta_smul (L : Submodule ℤ ℂ) {c : ℝ} (hc : c ≠ 0) (γ : ℂ) (τ : ℍ) :
    linearTheta (c • L) (c • γ) τ =
      (c : ℂ) * linearTheta L γ ((⟨c ^ 2, sq_pos_of_ne_zero hc⟩ : {r : ℝ // 0 < r}) • τ) := by
  let e := Submodule.equivMapOfInjective (DistribSMul.toLinearMap ℤ ℂ c)
    (smul_right_injective ℂ hc) L
  rw [Submodule.pointwise_smul_def, linearTheta, linearTheta, ← tsum_mul_left]
  -- Pointwise scalar multiplication of submodules is the image used by `e`.
  rw [← e.toEquiv.tsum_eq]
  refine tsum_congr fun v ↦ ?_
  have he : (e v : ℂ) = c • (v : ℂ) :=
    Submodule.coe_equivMapOfInjective_apply _ _ _ v
  simp only [LinearEquiv.coe_toEquiv, he]
  simp only [← smul_add, norm_smul, mul_pow,
    Real.norm_eq_abs, sq_abs, UpperHalfPlane.coe_pos_real_smul]
  simp only [Complex.real_smul]
  push_cast
  ring_nf

variable {L} [DiscreteTopology L] [IsZLattice ℝ L]

theorem linearTheta_vadd_eq_sum (hL : ZLattice.IsEven L) (a : ℤ) (c : ℕ) [NeZero c] (γ : dual L) (τ : ℍ) :
    linearTheta L γ (((a : ℝ) / c) +ᵥ τ) = ∑ y : L ⧸ ((c : ℝ) • L).submoduleOf L,
      cexp (2 * π * I * ((a * ‖(γ : ℂ)‖ ^ 2 / (2 * c) : ℝ) : ℂ)) * gaussTerm L hL a c (a • γ) y *
        linearTheta ((c : ℝ) • L) ((γ : ℂ) + (Quotient.out y : L)) τ := by
  rw [← (hasSum_linearTheta_add_out L (natCast_smul_le L c) _ _).tsum_eq, tsum_fintype]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  have hc : (c : ℝ) ≠ 0 := NeZero.ne _
  rw [linearTheta_vadd_eq_mul _ _ (fun w hw ↦ ?_)]
  · congr 1
    conv_rhs => rw [← Submodule.Quotient.mk_out y]
    rw [gaussTerm_mk, ← exp_add]
    congr 1
    simp only [SetLike.val_smul, ← Int.cast_smul_eq_zsmul ℝ, inner_smul_right, norm_add_sq_real,
      real_inner_comm (γ : ℂ)]
    push_cast
    field_simp
    ring
  · -- For `w = c u`, `(‖x + w‖² - ‖x‖²) a / c = 2 a ⟪x, u⟫ + a c ‖u‖²` with `x = γ + y`, an even
    -- integer since `⟪γ, u⟫` and `⟪y, u⟫` are integers.
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_smul_pointwise_iff_exists _ _ _ |>.mp hw
    obtain ⟨i, hi⟩ := isIntegral_iff.mp hL.isIntegral _ (Quotient.out y).property _ hu
    obtain ⟨i', hi'⟩ := mem_dual.mp γ.property _ hu
    obtain ⟨j, hj⟩ := isEven_iff.mp hL _ hu
    refine ⟨a * i' + a * i + a * c * j, ?_⟩
    rw [norm_add_sq_real, norm_smul, inner_smul_right, inner_add_left, hi, hi', mul_pow, hj,
      Real.norm_natCast]
    push_cast
    field_simp
    ring

end
end Paper60.CMBridgeWork.IdealCharacters.ThetaClasses
