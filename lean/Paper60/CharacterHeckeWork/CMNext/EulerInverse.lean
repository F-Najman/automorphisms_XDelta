import TauCeti.NumberTheory.ArithmeticFunction.BellSeries
import TauCeti.NumberTheory.ModularForms.Newforms.BadPrime.AtkinLehner
import TauCeti.NumberTheory.ModularForms.Newforms.FullEigenform

/-!
# Inverting weight-two newform coefficients

The inverse is taken for Dirichlet convolution. Its prime-power coefficients are
those of the local inverse Euler polynomials. The norm bound applies to the
highest degeneracy coefficient of a depleted newform.
-/

namespace Paper60.CharacterHeckeWork.CMNext

open ArithmeticFunction UpperHalfPlane HeckeRing.GL2 TauCeti PowerSeries
open scoped BigOperators

noncomputable section

variable {N : ℕ} [NeZero N] (f : Newform N 2)

/-- The arithmetic function of the Fourier coefficients of a normalized newform. -/
def newformCoefficients : ArithmeticFunction ℂ :=
  ⟨fun n ↦ (qExpansion 1 f.toCuspForm).coeff n,
    CuspFormClass.qExpansion_coeff_zero f.toCuspForm one_pos (one_mem_strictPeriods_Gamma1_map N)⟩

private theorem newformCoefficients_isMultiplicative : (newformCoefficients f).IsMultiplicative :=
  ⟨f.qExpansion_coeff_one, fun h ↦ by
    simpa [newformCoefficients] using f.toEigenform.qExpansion_coeff_mul f.toEigenform_qExpansion_coeff_one h⟩

private def eulerP (p : ℕ) : PowerSeries ℂ :=
  1 - C (newformCoefficients f p) * X + C (if p ∣ N then 0 else (p : ℂ)) * X ^ 2

/-- The arithmetic function whose values on prime powers are the corresponding
coefficients of the inverse Euler polynomials. -/
def inverseNewformCoefficients : ArithmeticFunction ℂ :=
  ⟨fun n ↦ if n = 0 then 0 else n.factorization.prod (fun p e ↦ coeff e (eulerP f p)), by simp⟩

private theorem inverseNewformCoefficients_isMultiplicative :
    (inverseNewformCoefficients f).IsMultiplicative := by
  refine IsMultiplicative.iff_ne_zero.mpr ⟨by simp [inverseNewformCoefficients], ?_⟩
  intro u v hu hv huv
  change (if u * v = 0 then 0 else (u * v).factorization.prod _) =
    (if u = 0 then 0 else u.factorization.prod _) * (if v = 0 then 0 else v.factorization.prod _)
  simp only [hu, hv, mul_ne_zero hu hv, ite_false]
  rw [Nat.factorization_mul_of_coprime huv, Finsupp.prod_add_index_of_disjoint huv.disjoint_primeFactors]

private theorem coeff_C_mul_X (x : ℂ) (n : ℕ) :
    coeff n (C x * X) = if n = 1 then x else 0 := by
  simpa only [pow_one] using (coeff_C_mul_X_pow x 1 n)

private theorem coeff_zero_eulerP (p : ℕ) : coeff 0 (eulerP f p) = 1 := by
  simp [eulerP, coeff_C_mul_X, coeff_C_mul_X_pow]

private theorem inverseNewformCoefficients_prime_pow {p : ℕ} (hp : p.Prime) (e : ℕ) :
    inverseNewformCoefficients f (p ^ e) = coeff e (eulerP f p) := by
  change (if p ^ e = 0 then 0 else (p ^ e).factorization.prod _) = _
  rw [if_neg (pow_ne_zero _ hp.ne_zero), hp.factorization_pow,
    Finsupp.prod_single_index (coeff_zero_eulerP f p)]

private theorem prime_recurrence {p : ℕ} (hp : p.Prime) (r : ℕ) :
    newformCoefficients f (p ^ (r + 2)) =
      newformCoefficients f p * newformCoefficients f (p ^ (r + 1)) -
        (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p * (p : ℂ) *
          newformCoefficients f (p ^ r) := by
  simpa [newformCoefficients] using f.toEigenform.qExpansion_coeff_prime_pow_add_two
    f.toEigenform_qExpansion_coeff_one hp r

private theorem bellSeries_mul_eulerP (hχ : f.χ = 1) {p : ℕ} (hp : p.Prime) :
    bellSeries p hp (newformCoefficients f) * eulerP f p = 1 := by
  have hψ : (MulChar.ofUnitHom f.χ : DirichletCharacter ℂ N) p = if p ∣ N then 0 else 1 := by
    rw [hχ]
    by_cases h : p ∣ N
    · rw [if_pos h]
      apply MulChar.map_nonunit
      rw [ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd]
      exact not_not_intro h
    · rw [if_neg h]
      let u := ZMod.unitOfCoprime p (hp.coprime_iff_not_dvd.mpr h)
      change MulChar.ofUnitHom 1 (u : ZMod N) = 1
      rw [MulChar.ofUnitHom_coe]
      rfl
  ext n
  rw [eulerP, mul_add, mul_sub, mul_one, map_add, map_sub, ← mul_assoc, ← mul_assoc]
  simp only [pow_one, coeff_mul_X_pow', coeff_mul_C]
  rw [show (bellSeries p hp (newformCoefficients f) * C (newformCoefficients f p) * X) =
    bellSeries p hp (newformCoefficients f) * C (newformCoefficients f p) * X ^ 1 by rw [pow_one],
    coeff_mul_X_pow', coeff_mul_C]
  simp only [coeff_bellSeries]
  cases n with
  | zero => simp [newformCoefficients, f.qExpansion_coeff_one]
  | succ n =>
    cases n with
    | zero => simp [newformCoefficients, f.qExpansion_coeff_one]
    | succ r =>
      have hr := prime_recurrence f hp r
      rw [hψ] at hr
      rw [show (if p ∣ N then 0 else 1 : ℂ) * p = if p ∣ N then 0 else (p : ℂ) by split_ifs <;> simp] at hr
      have hs : (coeff (r + 2) (1 : PowerSeries ℂ)) = 0 := by simp
      simp only [show r.succ.succ = r + 2 by omega, hs, show 1 ≤ r + 2 by omega,
        show 2 ≤ r + 2 by omega, if_true, coeff_mul_C, coeff_bellSeries,
        show r + 1 + 1 - 2 = r by omega, show r + 2 - 1 = r + 1 by omega]
      linear_combination hr

/-- The local inverse Euler polynomials combine to a global Dirichlet-convolution inverse. -/
theorem newformCoefficients_mul_inverse (hχ : f.χ = 1) :
    newformCoefficients f * inverseNewformCoefficients f = 1 := by
  apply ((newformCoefficients_isMultiplicative f).mul
    (inverseNewformCoefficients_isMultiplicative f)).eq_iff_forall_bellSeries_eq
      isMultiplicative_one |>.mpr
  intro p hp
  rw [map_mul, map_one]
  have he : bellSeries p hp (inverseNewformCoefficients f) = eulerP f p := by
    ext n
    rw [coeff_bellSeries, inverseNewformCoefficients_prime_pow f hp]
  rw [he, bellSeries_mul_eulerP f hχ hp]

private theorem norm_eulerP_coeff_lt (hχ : f.χ = 1) {p e : ℕ} (hp : p.Prime)
    (he : 0 < e) (hgood : ¬ p ∣ N → 2 ≤ e) (hbad : p ∣ N → ¬ p ^ 2 ∣ N) :
    ‖coeff e (eulerP f p)‖ < (p : ℝ) ^ e := by
  have hpR : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  rcases e with _ | e
  · omega
  rcases e with _ | e
  · have hd : p ∣ N := by by_contra hn; have := hgood hn; omega
    have hsq := f.qExpansion_coeff_prime_sq_of_isExactDivisor hp
      (TauCeti.Nat.IsExactDivisor.of_not_sq_dvd hp hd (hbad hd)) (χ₀ := 1) (by simpa using hχ)
    have hpcoeff : ‖newformCoefficients f p‖ = 1 := by
      change ‖(qExpansion 1 f.toCuspForm).coeff p‖ = 1
      rcases (sq_eq_one_iff.mp (by simpa only [Nat.cast_one, one_pow, one_mul, MonoidHom.one_apply, Units.val_one, div_one, sub_self, zpow_zero] using hsq : (qExpansion 1 f.toCuspForm).coeff p ^ 2 = 1)) with h | h <;> simp [h]
    simpa [eulerP, hpcoeff, coeff_C_mul_X, coeff_C_mul_X_pow] using hpR
  rcases e with _ | e
  · by_cases hd : p ∣ N
    · simpa [eulerP, hd, coeff_C_mul_X, coeff_C_mul_X_pow] using (pow_pos hp0 2)
    · have hlt : (p : ℝ) < p ^ (2 : ℕ) := by nlinarith
      simpa [eulerP, hd, coeff_C_mul_X, coeff_C_mul_X_pow, Complex.norm_natCast] using hlt
  · have h1 : (e + 3 : ℕ) ≠ 1 := by omega
    have h2 : (e + 3 : ℕ) ≠ 2 := by omega
    simpa [eulerP, coeff_C_mul_X, coeff_C_mul_X_pow, h1, h2, show e.succ.succ.succ = e + 3 by omega]
      using pow_pos hp0 (e + 3)

/-- When all primes occurring in `R` occur to at least the degree of the associated
Euler factor, with only first powers allowed in the original level, the inverse
coefficient at `R > 1` has norm strictly smaller than `R`. -/
theorem norm_inverseNewformCoefficients_lt (hχ : f.χ = 1) {R : ℕ} (hR : 1 < R)
    (hgood : ∀ p ∈ R.primeFactors, ¬ p ∣ N → 2 ≤ R.factorization p)
    (hbad : ∀ p ∈ R.primeFactors, p ∣ N → ¬ p ^ 2 ∣ N) :
    ‖inverseNewformCoefficients f R‖ < (R : ℝ) := by
  have hR0 : R ≠ 0 := by omega
  have hR1 : R ≠ 1 := by omega
  have hnonempty : R.primeFactors.Nonempty := Nat.nonempty_primeFactors.mpr hR
  have hlim (p : ℕ) (hp : p ∈ R.primeFactors) :
      ‖coeff (R.factorization p) (eulerP f p)‖ < (p : ℝ) ^ R.factorization p :=
    norm_eulerP_coeff_lt f hχ (Nat.prime_of_mem_primeFactors hp)
      (Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hp)) (hgood p hp) (hbad p hp)
  change ‖if R = 0 then 0 else R.factorization.prod _‖ < (R : ℝ)
  rw [if_neg hR0, Finsupp.prod, norm_prod]
  conv_rhs => rw [← Nat.prod_factorization_pow_eq_self hR0, Finsupp.prod, Nat.cast_prod]
  push_cast
  simp only [Nat.support_factorization]
  by_cases hz : ∃ p ∈ R.primeFactors, ‖coeff (R.factorization p) (eulerP f p)‖ = 0
  · obtain ⟨p, hp, hz⟩ := hz
    rw [Finset.prod_eq_zero hp hz]
    exact Finset.prod_pos fun p hp ↦ pow_pos (by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).pos) _
  · apply Finset.prod_lt_prod_of_nonempty₀ (fun p hp ↦ lt_of_le_of_ne (norm_nonneg _) ?_) hlim hnonempty
    exact fun h ↦ hz ⟨p, hp, h.symm⟩

end
end Paper60.CharacterHeckeWork.CMNext
