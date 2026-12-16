import Paper60.CharacterHeckeWork.CMNext.EulerInverse
import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke

/-!
# Top degeneracy coefficient for arbitrary nebentypus

This is the prime-power version of the argument in CMNext.OldformFricke.
The Fricke transform takes the original newform to a scalar multiple of
its conjugate. Computing the last degeneracy coefficient only requires
the three-term recursion at the one prime, including the bad-prime case.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort.Conductor
open Paper60.CharacterHeckeWork.CMNext
open ArithmeticFunction UpperHalfPlane HeckeRing.GL2 TauCeti CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped BigOperators MatrixGroups

noncomputable section

variable {N R L : ℕ} [NeZero N] [NeZero L] (f : Newform N 2) (hL : N * R = L)

omit [NeZero N] [NeZero L] in
private theorem oldRaise_dvd (hL : N * R = L) (d : R.divisors) : (d : ℕ) * N ∣ L := by
  rw [← hL, mul_comm N R]
  exact Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors d.property) N

private def oldRaise (d : R.divisors) : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2 :=
  have : NeZero (d : ℕ) := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL d)) f.toCuspForm

omit [NeZero L] in
private theorem oldRaise_coeff (d : R.divisors) (n : ℕ) :
    (qExpansion 1 (oldRaise f hL d)).coeff n =
      if (d : ℕ) ∣ n then newformCoefficients f (n / d) else 0 := by
  have : NeZero (d : ℕ) := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  exact CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map N)
    (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL d)) f.toCuspForm n

private theorem oldRaise_span (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2)
    (hFχ : F ∈ cuspFormCharSpace 2
      (f.χ.comp (ZMod.unitsMap (show N ∣ L from hL ▸ dvd_mul_right N R))))
    (hF : ∀ (p : ℕ) (hp : p.Prime) (hpL : p.Coprime L),
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) F =
        f.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right (hL ▸ dvd_mul_right N R)) • F) :
    ∃ c : R.divisors → ℂ, F = ∑ d : R.divisors, c d • oldRaise f hL d := by
  have hNdvd : N ∣ L := hL ▸ dvd_mul_right N R
  have hs := f.mem_span_levelRaise_of_comp_unitsMap_eq hNdvd
    rfl hFχ hF
  have hr0 : R ≠ 0 := by intro h; exact NeZero.ne L (by simpa [h] using hL.symm)
  have hs' : F ∈ Submodule.span ℂ (Set.range (oldRaise f hL)) := by
    refine Submodule.span_le.mpr ?_ hs
    rintro _ ⟨d, hdn, hd, rfl⟩
    have hdR : d ∣ R := Nat.dvd_of_mul_dvd_mul_right (NeZero.pos N) (by rwa [← hL, mul_comm N R] at hd)
    exact Submodule.subset_span ⟨⟨d, Nat.mem_divisors.mpr ⟨hdR, hr0⟩⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs'
  exact ⟨c, hc.symm⟩

private theorem fricke_oldRaise_coeff_one (d : R.divisors) :
    (qExpansion 1 (frickeOperatorCusp 2 (oldRaise f hL d))).coeff 1 =
      if (d : ℕ) = R then (R : ℂ)⁻¹ * f.frickePseudoEigenvalue else 0 := by
  have : NeZero (d : ℕ) := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  have hdR : (d : ℕ) ∣ R := Nat.dvd_of_mem_divisors d.property
  let e := R / (d : ℕ)
  have hde : (d : ℕ) * e = R := Nat.mul_div_cancel' hdR
  have hR0 : R ≠ 0 := (Nat.mem_divisors.mp d.property).2
  have he0 : e ≠ 0 := right_ne_zero_of_mul (hde ▸ hR0)
  let : NeZero e := ⟨he0⟩
  have hedvd : e ∣ R := ⟨d, by rw [mul_comm, hde]⟩
  let ed : R.divisors := ⟨e, Nat.mem_divisors.mpr ⟨hedvd, hR0⟩⟩
  have hfr : frickeOperatorCusp 2 f.toCuspForm = f.frickePseudoEigenvalue • f.conj.toCuspForm := by
    have h := f.normalizedFrickeOperatorCusp_eq_frickePseudoEigenvalue_smul
    simpa [normalizedFrickeOperatorCusp_def, atkinLehnerNormalizer] using h
  have h := frickeOperatorCusp_levelRaise
    (show (d : ℕ) * e * N = L by rw [hde, mul_comm, hL])
    (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL d))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL ed)) f.toCuspForm
  rw [hfr] at h
  have h' : frickeOperatorCusp 2 (oldRaise f hL d) =
      ((d : ℂ)⁻¹ * (e : ℂ) * f.frickePseudoEigenvalue) • oldRaise f.conj hL ed := by
    simpa [oldRaise, ← CuspForm.levelRaiseₗ_apply, map_smul, smul_smul] using h
  have hcoeff := congrArg (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map L) 2 1) h'
  rw [map_smul] at hcoeff
  change (qExpansion 1 (frickeOperatorCusp 2 (oldRaise f hL d))).coeff 1 =
    ((d : ℂ)⁻¹ * (e : ℂ) * f.frickePseudoEigenvalue) * (qExpansion 1 (oldRaise f.conj hL ed)).coeff 1 at hcoeff
  rw [hcoeff, oldRaise_coeff]
  by_cases he1 : e = 1
  · have hd : (d : ℕ) = R := by simpa [he1] using hde
    have h1 : newformCoefficients f.conj 1 = 1 := f.conj.qExpansion_coeff_one
    simp [ed, he1, hd, h1]
  · have hd : (d : ℕ) ≠ R := by
      intro h
      apply he1
      apply Nat.eq_of_mul_eq_mul_left (NeZero.pos (d : ℕ))
      simpa [← h] using hde
    simp [ed, he1, hd]

private def c₀ (f : Newform N 2) (q : ℕ) : ℂ :=
  (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) q * (q : ℂ)

omit [NeZero L] in
private theorem local_eq (q j : ℕ) (hq : q.Prime) (d : R.divisors) :
    (qExpansion 1 (oldRaise f hL d)).coeff (q ^ (j+2)) -
    newformCoefficients f q * (qExpansion 1 (oldRaise f hL d)).coeff (q ^ (j+1)) +
    c₀ f q * (qExpansion 1 (oldRaise f hL d)).coeff (q ^ j) =
    if (d : ℕ) = q ^ (j+2) then 1 else 0 := by
  rw [oldRaise_coeff, oldRaise_coeff, oldRaise_coeff]
  by_cases hd : (d : ℕ) ∣ q ^ (j+2)
  · obtain ⟨i, hi, he⟩ := (Nat.dvd_prime_pow hq).mp hd
    rw [he, ite_eq_left (he ▸ hd), Nat.pow_div hi hq.pos]
    have hpow := pow_right_strictMono₀ hq.one_lt
    simp only [hpow.injective.eq_iff, Nat.pow_dvd_pow_iff_le_right hq.one_lt]
    by_cases h : i = j+2
    · simp [h, newformCoefficients, f.qExpansion_coeff_one]
    rw [ite_eq_right h, ite_eq_left (show i ≤ j+1 by omega), Nat.pow_div (by omega : i ≤ j+1) hq.pos]
    by_cases he' : i = j+1
    · simp [he', show j + 2 - (j + 1) = 1 by omega, newformCoefficients, f.qExpansion_coeff_one]
    rw [ite_eq_left (show i ≤ j by omega), Nat.pow_div (by omega : i ≤ j) hq.pos,
      show j+2-i = j-i+2 by omega, show j+1-i = j-i+1 by omega]
    have hrec : newformCoefficients f (q ^ (j-i+2)) =
        newformCoefficients f q * newformCoefficients f (q ^ (j-i+1)) -
        c₀ f q * newformCoefficients f (q ^ (j-i)) := by
      simpa [newformCoefficients, c₀] using f.toEigenform.qExpansion_coeff_prime_pow_add_two
        f.toEigenform_qExpansion_coeff_one hq (j-i)
    linear_combination hrec
  · have hd₁ : ¬ (d : ℕ) ∣ q ^ (j+1) :=
      fun h => hd (h.trans (pow_dvd_pow _ (by omega)))
    have hd₀ : ¬ (d : ℕ) ∣ q ^ j :=
      fun h => hd (h.trans (pow_dvd_pow _ (by omega)))
    have hne : (d : ℕ) ≠ q ^ (j+2) := fun h => hd (dvd_of_eq h)
    simp [hd, hd₀, hd₁, hne]

/-- Depletion of a single prime at raised level q^r, r ≥ 2, forces
the Fricke leading term to have norm < 1. In fact it vanishes if r > 2. -/
theorem fricke_coeff_one_old {N R L q r : ℕ} [NeZero N] [NeZero L] (g : Newform N 2)
    (hL : N * R = L) (hq : q.Prime) (hr : 2 ≤ r) (hR : R = q ^ r)
    (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2)
    (hFχ : F ∈ cuspFormCharSpace 2
      (g.χ.comp (ZMod.unitsMap (show N ∣ L from hL ▸ dvd_mul_right N R))))
    (hF : ∀ (p : ℕ) (hp : p.Prime) (hpL : p.Coprime L),
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) F =
        g.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right (hL ▸ dvd_mul_right N R)) • F)
    (hFun : (qExpansion 1 F).coeff 1 = 1)
    (hdep : ∀ d, d ∣ R → 1 < d → (qExpansion 1 F).coeff d = 0) :
    ‖(qExpansion 1 (frickeOperatorCusp 2 F)).coeff 1‖ < 1 ∧
      (2 < r → (qExpansion 1 (frickeOperatorCusp 2 F)).coeff 1 = 0) := by
  obtain ⟨j, rfl⟩ : ∃ j, r = j + 2 := ⟨r - 2, by omega⟩
  have hp : 0 < R := hR.symm ▸ pow_pos hq.pos _
  let t : R.divisors := ⟨R, Nat.mem_divisors.mpr ⟨dvd_rfl, hp.ne'⟩⟩
  obtain ⟨c, hc⟩ := oldRaise_span g hL F hFχ hF
  let L₁ (n : ℕ) := CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map L) 2 n
  let D := L₁ (q ^ (j+2)) - newformCoefficients g q • L₁ (q ^ (j+1)) + c₀ g q • L₁ (q ^ j)
  have he : D F = c t := by
    rw [hc, map_sum, Finset.sum_eq_single t]
    · rw [map_smul]
      simp only [D, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, L₁,
        CuspForm.qExpansionCoeffₗ_apply]
      rw [local_eq g hL q j hq, ite_eq_left (show (t : ℕ) = q ^ (j+2) from hR), mul_one]
    · intro d _ hd
      rw [map_smul]
      simp only [D, LinearMap.add_apply, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul, L₁,
        CuspForm.qExpansionCoeffₗ_apply]
      rw [local_eq g hL q j hq, ite_eq_right (fun h => hd (Subtype.ext (h.trans hR.symm))), mul_zero]
    · simp
  have hfr : (qExpansion 1 (frickeOperatorCusp 2 F)).coeff 1 =
      c t * ((R : ℂ)⁻¹ * g.frickePseudoEigenvalue) := by
    change L₁ 1 (frickeOperatorCusp 2 F) = _
    rw [hc, map_sum, map_sum, Finset.sum_eq_single t]
    · simp only [map_smul, smul_eq_mul, L₁, CuspForm.qExpansionCoeffₗ_apply, fricke_oldRaise_coeff_one]
      simp [t]
    · intro d _ hd
      have hd' : (d : ℕ) ≠ R := fun h => hd (Subtype.ext h)
      simp only [map_smul, smul_eq_mul, L₁, CuspForm.qExpansionCoeffₗ_apply, fricke_oldRaise_coeff_one]
      simp [hd']
    · simp
  have hd (i : ℕ) (hi : 0 < i) (hij : i ≤ j + 2) :
      (qExpansion 1 F).coeff (q ^ i) = 0 :=
    hdep _ (hR ▸ pow_dvd_pow q hij) (one_lt_pow₀ hq.one_lt hi.ne')
  change (qExpansion 1 F).coeff (q ^ (j+2)) -
    newformCoefficients g q * (qExpansion 1 F).coeff (q ^ (j+1)) +
    c₀ g q * (qExpansion 1 F).coeff (q ^ j) = c t at he
  rw [hd _ (by omega) le_rfl, hd _ (by omega) (by omega), mul_zero, sub_zero, zero_add] at he
  rw [hfr, ← he]
  by_cases hj : j = 0
  · subst j
    rw [pow_zero, hFun, mul_one]
    refine ⟨?_, by omega⟩
    rw [norm_mul, norm_mul, g.norm_frickePseudoEigenvalue, mul_one,
      norm_inv, Complex.norm_natCast, ← div_eq_mul_inv, div_lt_one (by positivity)]
    have hqR : q < R := by
      rw [hR]
      simpa only [pow_one] using pow_lt_pow_right₀ hq.one_lt (show 1 < 0 + 2 by decide)
    rw [c₀, norm_mul, Complex.norm_natCast]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (by positivity)
      (DirichletCharacter.norm_le_one _ _)) (by exact_mod_cast hqR)
  · rw [hd j (by omega) (by omega), mul_zero, zero_mul]
    simp

#print axioms fricke_coeff_one_old
end

end Paper60.OggPort.Conductor
