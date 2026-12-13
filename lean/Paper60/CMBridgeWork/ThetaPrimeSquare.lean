import Paper60.CMBridgeWork.QuadraticPrimes
import Paper60.CMBridgeWork.TwoPrimePowers

/-! The prime and prime-square theta coefficients for the Hecke characters of §6. -/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal Module TauCeti
open CMThetaForms (HeckeChar thetaCoeff)
open scoped NumberField

noncomputable section

variable {K : Type*} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

private theorem dvd_span_pow_of_absNorm_eq_pow {I : Ideal (𝓞 K)} {p r : ℕ}
    (hI : absNorm I = p ^ r) : I ∣ (span {(p : 𝓞 K)}) ^ r := by
  rw [Ideal.dvd_iff_le, Ideal.span_singleton_pow, Ideal.span_singleton_le_iff_mem]
  simpa only [hI, Nat.cast_pow] using Ideal.absNorm_mem I

private theorem absNorm_eq_pow_ne_zero {P : Ideal (𝓞 K)} {p m : ℕ} (hp : p.Prime)
    (hNP : absNorm P = p ^ m) : P ≠ 0 := by
  intro h
  rw [h, Ideal.zero_eq_bot, Ideal.absNorm_bot] at hNP
  exact (pow_ne_zero _ hp.ne_zero) hNP.symm

private theorem exists_pow_of_absNorm_eq_pow (P : Ideal (𝓞 K)) {p e m r : ℕ} (hp : p.Prime)
    (hP : P.IsPrime) (hNP : absNorm P = p ^ m) (hprincipal : span {(p : 𝓞 K)} = P ^ e)
    {I : Ideal (𝓞 K)} (hI : absNorm I = p ^ r) :
    ∃ a : ℕ, m * a = r ∧ I = P ^ a := by
  have hdvd := dvd_span_pow_of_absNorm_eq_pow hI
  rw [hprincipal, ← pow_mul] at hdvd
  have hdvd' : I ∣ twoPrimePowers P 1 (e * r, 0) := by
    simpa only [twoPrimePowers_one_right] using hdvd
  obtain ⟨⟨a, b⟩, -, hi⟩ := exists_twoPrimePowers_of_dvd P 1 (Or.inl hP) (Or.inr rfl)
    (absNorm_eq_pow_ne_zero hp hNP) one_ne_zero hdvd'
  rw [twoPrimePowers_one_right] at hi
  change I = P ^ a at hi
  refine ⟨a, Nat.pow_right_injective hp.two_le ?_, hi⟩
  change p ^ (m * a) = p ^ r
  rw [pow_mul, ← hNP, ← map_pow, ← hi, hI]

private theorem exists_mul_pow_of_absNorm_eq_pow (P Q : Ideal (𝓞 K)) {p r : ℕ} (hp : p.Prime)
    (hP : P.IsPrime) (hQ : Q.IsPrime) (hNP : absNorm P = p) (hNQ : absNorm Q = p)
    (hprincipal : span {(p : 𝓞 K)} = P * Q) {I : Ideal (𝓞 K)} (hI : absNorm I = p ^ r) :
    ∃ a b : ℕ, a + b = r ∧ I = P ^ a * Q ^ b := by
  have hdvd := dvd_span_pow_of_absNorm_eq_pow hI
  rw [hprincipal, mul_pow] at hdvd
  have hP0 := absNorm_eq_pow_ne_zero hp (m := 1) (by rwa [pow_one] : absNorm P = p ^ 1)
  have hQ0 := absNorm_eq_pow_ne_zero hp (m := 1) (by rwa [pow_one] : absNorm Q = p ^ 1)
  obtain ⟨⟨a, b⟩, -, hi⟩ := exists_twoPrimePowers_of_dvd P Q (Or.inl hP) (Or.inl hQ) hP0 hQ0
    (x := (r, r)) hdvd
  change I = P ^ a * Q ^ b at hi
  refine ⟨a, b, Nat.pow_right_injective hp.two_le ?_, hi⟩
  change p ^ (a + b) = p ^ r
  calc
    p ^ (a + b) = absNorm P ^ a * absNorm Q ^ b := by rw [pow_add, hNP, hNQ]
    _ = absNorm I := by rw [hi, map_mul, map_pow, map_pow]
    _ = p ^ r := hI

private theorem thetaCoeff_eq_sum (ξ : HeckeChar K σ f) {n : ℕ} {s : Finset (Ideal (𝓞 K))}
    (hs : ∀ I, absNorm I = n ↔ I ∈ s) :
    thetaCoeff ξ n = ∑ I ∈ s, ξ.toFun I := by
  unfold thetaCoeff
  exact finsum_cond_eq_sum_of_cond_iff ξ.toFun (fun {I} _ => hs I)

/-- The coefficient at an inert prime vanishes. -/
theorem thetaCoeff_inert_prime (ξ : HeckeChar K σ f) {p : ℕ} (hp : p.Prime)
    (hP : (span {(p : 𝓞 K)}).IsPrime) (hNP : absNorm (span {(p : 𝓞 K)}) = p ^ 2) :
    thetaCoeff ξ p = 0 := by
  classical
  have h := thetaCoeff_eq_sum ξ (s := ∅) (n := p)
  rw [Finset.sum_empty] at h
  apply h
  intro I
  simp only [Finset.notMem_empty, iff_false]
  intro hi
  obtain ⟨a, ha, -⟩ := exists_pow_of_absNorm_eq_pow _ hp hP hNP
    (pow_one _).symm (r := 1) (by rwa [pow_one])
  omega

/-- At the square of an inert prime, the principal prime ideal is the only contributing ideal. -/
theorem thetaCoeff_inert_prime_sq (ξ : HeckeChar K σ f) {p : ℕ} (hp : p.Prime)
    (hP : (span {(p : 𝓞 K)}).IsPrime) (hNP : absNorm (span {(p : 𝓞 K)}) = p ^ 2) :
    thetaCoeff ξ (p ^ 2) = ξ.toFun (span {(p : 𝓞 K)}) := by
  classical
  rw [thetaCoeff_eq_sum ξ (s := {span {(p : 𝓞 K)}}), Finset.sum_singleton]
  intro I
  rw [Finset.mem_singleton]
  constructor
  · intro hi
    obtain ⟨a, ha, hI⟩ := exists_pow_of_absNorm_eq_pow _ hp hP hNP (pow_one _).symm hi
    have : a = 1 := by omega
    simpa only [this, pow_one] using hI
  · rintro rfl
    exact hNP

/-- At a ramified prime the coefficient is the value of the unique prime ideal above it. -/
theorem thetaCoeff_ramified_prime (ξ : HeckeChar K σ f) {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) (hP : P.IsPrime) (hNP : absNorm P = p)
    (hprincipal : span {(p : 𝓞 K)} = P ^ 2) :
    thetaCoeff ξ p = ξ.toFun P := by
  classical
  rw [thetaCoeff_eq_sum ξ (s := {P}), Finset.sum_singleton]
  intro I
  rw [Finset.mem_singleton]
  constructor
  · intro hi
    obtain ⟨a, ha, hI⟩ := exists_pow_of_absNorm_eq_pow P hp hP
      (m := 1) (r := 1) (by rwa [pow_one]) hprincipal (by rwa [pow_one])
    have : a = 1 := by omega
    simpa only [this, pow_one] using hI
  · rintro rfl
    exact hNP

/-- At a split prime the two primes above it give the two summands in the theta coefficient. -/
theorem thetaCoeff_split_prime (ξ : HeckeChar K σ f) {p : ℕ} (hp : p.Prime)
    (P Q : Ideal (𝓞 K)) (hP : P.IsPrime) (hQ : Q.IsPrime) (hne : P ≠ Q)
    (hNP : absNorm P = p) (hNQ : absNorm Q = p) (hprincipal : span {(p : 𝓞 K)} = P * Q) :
    thetaCoeff ξ p = ξ.toFun P + ξ.toFun Q := by
  classical
  rw [thetaCoeff_eq_sum ξ (s := {P, Q}), Finset.sum_pair hne]
  intro I
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi
    obtain ⟨a, b, hab, hI⟩ := exists_mul_pow_of_absNorm_eq_pow P Q hp hP hQ hNP hNQ
      hprincipal (r := 1) (by rwa [pow_one])
    have hab' : (a = 1 ∧ b = 0) ∨ (a = 0 ∧ b = 1) := by omega
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simpa only [pow_one, pow_zero, mul_one] using hI)
    · exact Or.inr (by simpa only [pow_one, pow_zero, one_mul] using hI)
  · rintro (rfl | rfl)
    · exact hNP
    · exact hNQ

/-- At the square of a split prime the three ideals are `P²`, `P Q`, and `Q²`. -/
theorem thetaCoeff_split_prime_sq (ξ : HeckeChar K σ f) {p : ℕ} (hp : p.Prime)
    (P Q : Ideal (𝓞 K)) (hP : P.IsPrime) (hQ : Q.IsPrime) (hne : P ≠ Q)
    (hNP : absNorm P = p) (hNQ : absNorm Q = p) (hprincipal : span {(p : 𝓞 K)} = P * Q) :
    thetaCoeff ξ (p ^ 2) = ξ.toFun P ^ 2 + ξ.toFun (P * Q) + ξ.toFun Q ^ 2 := by
  classical
  have hP0 := absNorm_eq_pow_ne_zero hp (m := 1) (by rwa [pow_one] : absNorm P = p ^ 1)
  have hQ0 := absNorm_eq_pow_ne_zero hp (m := 1) (by rwa [pow_one] : absNorm Q = p ^ 1)
  have hP2 : P ^ 2 ≠ P * Q := fun he => hne (mul_left_cancel₀ hP0 (by simpa only [pow_two] using he))
  have hPQ : P * Q ≠ Q ^ 2 := fun he => hne (mul_right_cancel₀ hQ0 (by simpa only [pow_two] using he))
  have hQ2 : P ^ 2 ≠ Q ^ 2 := fun he => hne (pow_left_injective two_ne_zero he)
  have hPmem : P ^ 2 ∉ ({P * Q, Q ^ 2} : Finset (Ideal (𝓞 K))) := by
    simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using And.intro hP2 hQ2
  have hξ (I : Ideal (𝓞 K)) : ξ.toFun (I ^ 2) = ξ.toFun I ^ 2 := by
    rw [pow_two, ξ.map_mul, pow_two]
  rw [thetaCoeff_eq_sum ξ (s := {P ^ 2, P * Q, Q ^ 2}), Finset.sum_insert hPmem,
    Finset.sum_pair hPQ, hξ, hξ, add_assoc]
  intro I
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hi
    obtain ⟨a, b, hab, hI⟩ := exists_mul_pow_of_absNorm_eq_pow P Q hp hP hQ hNP hNQ
      hprincipal hi
    have hab' : (a = 2 ∧ b = 0) ∨ (a = 1 ∧ b = 1) ∨ (a = 0 ∧ b = 2) := by omega
    rcases hab' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl (by simpa only [pow_zero, mul_one] using hI)
    · exact Or.inr (Or.inl (by simpa only [pow_one] using hI))
    · exact Or.inr (Or.inr (by simpa only [pow_zero, one_mul] using hI))
  · rintro (rfl | rfl | rfl) <;> simp only [map_mul, hNP, hNQ, pow_two]

/-- At every prime away from the discriminant, the prime-square theta relation recovers the
quadratic character in the nebentypus. -/
theorem thetaCoeff_prime_sq_sub_thetaCoeff_sq (hK : finrank ℚ K = 2) {D p : ℕ}
    (hD : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hp : p.Prime) (hpD : ¬ p ∣ D) :
    thetaCoeff ξ p ^ 2 - thetaCoeff ξ (p ^ 2) =
      (kroneckerSym (-(D : ℤ)) p : ℂ) * ξ.toFun (span {(p : 𝓞 K)}) := by
  have : Fact p.Prime := ⟨hp⟩
  have hzero : kroneckerSym (-(D : ℤ)) p ≠ 0 := by
    intro hz
    have hχ := Multiquadratic.fundamentalDiscriminantChar_intCast
      (Multiquadratic.isFundamentalDiscr_discr hK) (p : ℤ)
    have hsym : kroneckerSym (discr K) p = 0 := hD.symm ▸ hz
    rw [Int.cast_natCast, hsym] at hχ
    have hram := (Multiquadratic.fundamentalDiscriminantChar_discr_eq_zero_iff hK p).mp hχ
    have hdvd := (NumberField.mem_ramifiedPrimes_iff_dvd_discr hp).mp hram
    rw [hD, dvd_neg, Int.natCast_dvd_natCast] at hdvd
    exact hpD hdvd
  rcases (kroneckerSym_trichotomy (-(D : ℤ)) p).resolve_left hzero with hsplit | hinert
  · have ht : DimensionBridge.splitType D p = .split := by
      simp only [DimensionBridge.splitType, hsplit, ite_true]
    obtain ⟨P, Q, hP, hQ, hne, hNP, hNQ, hprincipal⟩ := split_prime_ideals hK hD hp ht
    rw [thetaCoeff_split_prime ξ hp P Q hP hQ hne hNP hNQ hprincipal,
      thetaCoeff_split_prime_sq ξ hp P Q hP hQ hne hNP hNQ hprincipal, hsplit,
      Int.cast_one, one_mul, hprincipal, ξ.map_mul]
    ring
  · have ht : DimensionBridge.splitType D p = .inert := by
      simp [DimensionBridge.splitType, hinert]
    obtain ⟨hP, hNP⟩ := inert_prime_ideal hK hD hp ht
    rw [thetaCoeff_inert_prime ξ hp hP hNP, thetaCoeff_inert_prime_sq ξ hp hP hNP, hinert]
    simp

end

end Paper60.CMBridgeWork.IdealCharacters

#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_inert_prime
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_inert_prime_sq
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_ramified_prime
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_split_prime
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_split_prime_sq
#print axioms Paper60.CMBridgeWork.IdealCharacters.thetaCoeff_prime_sq_sub_thetaCoeff_sq
