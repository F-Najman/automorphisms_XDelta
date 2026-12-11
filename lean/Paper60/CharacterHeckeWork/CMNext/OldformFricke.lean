import Paper60.CharacterHeckeWork.CMNext.EulerInverse
import TauCeti.NumberTheory.ModularForms.Newforms.Associated
import TauCeti.NumberTheory.ModularForms.Newforms.Fricke

/-!
# The Fricke operator on a depleted oldform

The first coefficient of the Fricke transform sees only the largest degeneracy index.
If the oldform is Fricke eigen and normalized, the coefficient of this index has norm
exactly the index. Divisor-indexed depletion computes the same coefficient by inversion.
-/

namespace Paper60.CharacterHeckeWork.CMNext

open ArithmeticFunction UpperHalfPlane HeckeRing.GL2 TauCeti CongruenceSubgroup
open Matrix.SpecialLinearGroup
open scoped BigOperators MatrixGroups

noncomputable section

variable {N R L : ℕ} [NeZero N] [NeZero L] (f : Newform N 2) (hL : N * R = L)

private theorem oldRaise_dvd (hL : N * R = L) (d : R.divisors) : (d : ℕ) * N ∣ L := by
  rw [← hL, mul_comm N R]
  exact Nat.mul_dvd_mul_right (Nat.dvd_of_mem_divisors d.property) N

private def oldRaise (d : R.divisors) : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2 :=
  haveI : NeZero (d : ℕ) := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  CuspForm.levelRaise d (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL d)) f.toCuspForm

private theorem oldRaise_coeff (d : R.divisors) (n : ℕ) :
    (qExpansion 1 (oldRaise f hL d)).coeff n =
      if (d : ℕ) ∣ n then newformCoefficients f (n / d) else 0 := by
  haveI : NeZero (d : ℕ) := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  exact CuspForm.qExpansion_levelRaise_coeff (one_mem_strictPeriods_Gamma1_map N)
    (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL d)) f.toCuspForm n

private theorem oldRaise_span (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2)
    (hfχ : f.χ = 1) (hFχ : F ∈ cuspFormCharSpace 2 1)
    (hF : ∀ (p : ℕ) (hp : p.Prime) (hpL : p.Coprime L),
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) F =
        f.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right (hL ▸ dvd_mul_right N R)) • F) :
    ∃ c : R.divisors → ℂ, F = ∑ d : R.divisors, c d • oldRaise f hL d := by
  have hNdvd : N ∣ L := hL ▸ dvd_mul_right N R
  have hs := f.mem_span_levelRaise_of_comp_unitsMap_eq hNdvd
    (show f.χ.comp (ZMod.unitsMap hNdvd) = 1 by rw [hfχ, MonoidHom.one_comp]) hFχ hF
  have hr0 : R ≠ 0 := by intro h; exact NeZero.ne L (by simpa [h] using hL.symm)
  have hs' : F ∈ Submodule.span ℂ (Set.range (oldRaise f hL)) := by
    refine Submodule.span_le.mpr ?_ hs
    rintro _ ⟨d, hdn, hd, rfl⟩
    have hdR : d ∣ R := Nat.dvd_of_mul_dvd_mul_right (NeZero.pos N) (by rwa [← hL, mul_comm N R] at hd)
    exact Submodule.subset_span ⟨⟨d, Nat.mem_divisors.mpr ⟨hdR, hr0⟩⟩, rfl⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp hs'
  exact ⟨c, hc.symm⟩

private theorem fricke_oldRaise_coeff_one (hfχ : f.χ = 1) (d : R.divisors) :
    (qExpansion 1 (frickeOperatorCusp 2 (oldRaise f hL d))).coeff 1 =
      if (d : ℕ) = R then (R : ℂ)⁻¹ * f.frickeSign hfχ else 0 := by
  haveI : NeZero (d : ℕ) := ⟨(Nat.pos_of_mem_divisors d.property).ne'⟩
  have hdR : (d : ℕ) ∣ R := Nat.dvd_of_mem_divisors d.property
  let e := R / (d : ℕ)
  have hde : (d : ℕ) * e = R := Nat.mul_div_cancel' hdR
  have hR0 : R ≠ 0 := (Nat.mem_divisors.mp d.property).2
  have he0 : e ≠ 0 := right_ne_zero_of_mul (hde ▸ hR0)
  letI : NeZero e := ⟨he0⟩
  have hedvd : e ∣ R := ⟨d, by rw [mul_comm, hde]⟩
  let ed : R.divisors := ⟨e, Nat.mem_divisors.mpr ⟨hedvd, hR0⟩⟩
  have hfr : frickeOperatorCusp 2 f.toCuspForm = f.frickeSign hfχ • f.toCuspForm := by
    have h := f.normalizedFrickeOperatorCusp_eq_frickeSign_smul hfχ
    simpa [normalizedFrickeOperatorCusp_def, atkinLehnerNormalizer] using h
  have h := frickeOperatorCusp_levelRaise
    (show (d : ℕ) * e * N = L by rw [hde, mul_comm, hL])
    (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL d))
    (Gamma1_map_le_conjAct_scaleGL_of_dvd (oldRaise_dvd hL ed)) f.toCuspForm
  rw [hfr] at h
  have h' : frickeOperatorCusp 2 (oldRaise f hL d) =
      ((d : ℂ)⁻¹ * (e : ℂ) * f.frickeSign hfχ) • oldRaise f hL ed := by
    simpa [oldRaise, ← CuspForm.levelRaiseₗ_apply, map_smul, smul_smul] using h
  have hcoeff := congrArg (CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map L) 2 1) h'
  rw [map_smul] at hcoeff
  change (qExpansion 1 (frickeOperatorCusp 2 (oldRaise f hL d))).coeff 1 =
    ((d : ℂ)⁻¹ * (e : ℂ) * f.frickeSign hfχ) * (qExpansion 1 (oldRaise f hL ed)).coeff 1 at hcoeff
  rw [hcoeff, oldRaise_coeff]
  by_cases he1 : e = 1
  · have hd : (d : ℕ) = R := by simpa [he1] using hde
    simp [ed, he1, hd, newformCoefficients, f.qExpansion_coeff_one]
  · have hd : (d : ℕ) ≠ R := by
      intro h
      apply he1
      apply Nat.eq_of_mul_eq_mul_left (NeZero.pos (d : ℕ))
      simpa [← h] using hde
    simp [ed, he1, hd]

private def degeneracyCoefficients (c : R.divisors → ℂ) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if hn : n ∈ R.divisors then c ⟨n, hn⟩ else 0, by simp⟩

private def cuspCoefficients (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2) : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (qExpansion 1 F).coeff n,
    CuspFormClass.qExpansion_coeff_zero F one_pos (one_mem_strictPeriods_Gamma1_map L)⟩

private theorem oldRaise_sum_convolution (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2)
    (c : R.divisors → ℂ) (hc : F = ∑ d : R.divisors, c d • oldRaise f hL d) :
    degeneracyCoefficients c * newformCoefficients f = cuspCoefficients F := by
  ext n
  let ℓ := CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map L) 2 n
  change _ = ℓ F
  rw [hc, map_sum, ArithmeticFunction.mul_apply,
    Nat.sum_divisorsAntidiagonal (fun d q ↦ degeneracyCoefficients c d * newformCoefficients f q)]
  simp only [degeneracyCoefficients, ArithmeticFunction.coe_mk]
  by_cases hn : n = 0
  · subst n
    simp [ℓ, CuspFormClass.qExpansion_coeff_zero _ one_pos (one_mem_strictPeriods_Gamma1_map L)]
  · let s := R.divisors ∩ n.divisors
    trans ∑ d ∈ s, (if hd : d ∈ R.divisors then c ⟨d, hd⟩ else 0) *
      newformCoefficients f (n / d)
    · symm
      exact Finset.sum_subset Finset.inter_subset_right fun d hd hds ↦ by
        have hnd : d ∉ R.divisors := fun h ↦ hds (Finset.mem_inter.mpr ⟨h, hd⟩)
        simp [hnd]
    · simp only [map_smul, smul_eq_mul, ℓ, CuspForm.qExpansionCoeffₗ_apply, oldRaise_coeff]
      change _ = ∑ d ∈ R.divisors.attach, c d * if (d : ℕ) ∣ n then
        newformCoefficients f (n / d) else 0
      calc
        _ = ∑ d ∈ s, (if hd : d ∈ R.divisors then c ⟨d, hd⟩ else 0) *
            (if d ∣ n then newformCoefficients f (n / d) else 0) := by
          apply Finset.sum_congr rfl
          intro d hd
          simp [(Nat.mem_divisors.mp (Finset.mem_inter.mp hd).2).1]
        _ = ∑ d ∈ R.divisors, (if hd : d ∈ R.divisors then c ⟨d, hd⟩ else 0) *
            (if d ∣ n then newformCoefficients f (n / d) else 0) := by
          apply Finset.sum_subset (show s ⊆ R.divisors from Finset.inter_subset_left)
          intro d hd hds
          have hd' : ¬ d ∣ n := fun h ↦ hds (Finset.mem_inter.mpr ⟨hd, Nat.mem_divisors.mpr ⟨h, hn⟩⟩)
          simp [hd']
        _ = _ := by
          conv_lhs => rw [← Finset.sum_attach]
          apply Finset.sum_congr rfl
          intro d hd
          simp [d.property]

/-- A normalized Fricke eigenform at level `N * R` in the oldspace of `f` cannot have
all its coefficients at nontrivial divisors of `R` vanish when the inverse Euler
coefficient is too small to give its top degeneracy coefficient. -/
theorem not_exists_fricke_oldform_with_depleted_divisor_coefficients
    (F : CuspForm ((Gamma1 L).map (mapGL ℝ)) 2)
    (hfχ : f.χ = 1) (hFχ : F ∈ cuspFormCharSpace 2 1)
    (hF : ∀ (p : ℕ) (hp : p.Prime) (hpL : p.Coprime L),
      heckeTCuspNat 2 p (_hn := ⟨hp.ne_zero⟩) F =
        f.eigenvalue ⟨p, hp.pos⟩ (hpL.coprime_dvd_right (hL ▸ dvd_mul_right N R)) • F)
    (hFun : (qExpansion 1 F).coeff 1 = 1)
    (hdep : ∀ d, d ∣ R → 1 < d → (qExpansion 1 F).coeff d = 0)
    (hR : 1 < R)
    (hgood : ∀ p ∈ R.primeFactors, ¬ p ∣ N → 2 ≤ R.factorization p)
    (hbad : ∀ p ∈ R.primeFactors, p ∣ N → ¬ p ^ 2 ∣ N)
    (ε : ℂ) (hε : ‖ε‖ = 1) (hfr : frickeOperatorCusp 2 F = ε • F) : False := by
  obtain ⟨c, hc⟩ := oldRaise_span f hL F hfχ hFχ hF
  have hb : degeneracyCoefficients c = cuspCoefficients F * inverseNewformCoefficients f := by
    rw [← oldRaise_sum_convolution f hL F c hc, mul_assoc, newformCoefficients_mul_inverse f hfχ, mul_one]
  let r : R.divisors := ⟨R, Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩⟩
  have hbr : c r = inverseNewformCoefficients f R := by
    have he := DFunLike.congr_fun hb R
    change (if h : R ∈ R.divisors then c ⟨R, h⟩ else 0) = _ at he
    rw [dite_eq_left r.property, ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal (fun d q ↦ cuspCoefficients F d * inverseNewformCoefficients f q)] at he
    rw [Finset.sum_eq_single 1] at he
    · simpa [r, cuspCoefficients, hFun] using he
    · intro d hd hd1
      have hd' := Nat.mem_divisors.mp hd
      rw [show cuspCoefficients F d = 0 from hdep d hd'.1 (by have := Nat.pos_of_dvd_of_pos hd'.1 (by omega); omega), zero_mul]
    · exact fun h ↦ (h (Nat.mem_divisors.mpr ⟨one_dvd R, by omega⟩)).elim
  have hnorm := norm_inverseNewformCoefficients_lt f hfχ hR hgood hbad
  rw [← hbr] at hnorm
  let ℓ := CuspForm.qExpansionCoeffₗ one_pos (one_mem_strictPeriods_Gamma1_map L) 2 1
  have hfcoeff := congrArg ℓ hfr
  have hfrsum : frickeOperatorCusp 2 F =
      ∑ d : R.divisors, c d • frickeOperatorCusp 2 (oldRaise f hL d) := by
    rw [hc, map_sum]
    simp only [map_smul]
  rw [map_smul, show ℓ F = 1 from hFun, smul_eq_mul, mul_one, hfrsum, map_sum] at hfcoeff
  simp only [map_smul, smul_eq_mul, ℓ, CuspForm.qExpansionCoeffₗ_apply,
    fricke_oldRaise_coeff_one f hL hfχ] at hfcoeff
  rw [Finset.sum_eq_single r] at hfcoeff
  · have hre := congrArg norm hfcoeff
    have hfsgn : ‖f.frickeSign hfχ‖ = 1 := by
      rcases f.frickeSign_eq_one_or_neg_one hfχ with h | h <;> simp [h]
    simp only [r, ↓reduceIte, norm_mul, norm_inv, Complex.norm_natCast, hfsgn, mul_one, hε] at hre
    have hRr : (0 : ℝ) < R := by exact_mod_cast (show 0 < R by omega)
    rw [← div_eq_mul_inv, div_eq_iff hRr.ne', one_mul] at hre
    exact hnorm.ne hre
  · intro d _ hd
    have hd' : (d : ℕ) ≠ R := fun h ↦ hd (Subtype.ext h)
    simp [hd']
  · simp

end
end Paper60.CharacterHeckeWork.CMNext
