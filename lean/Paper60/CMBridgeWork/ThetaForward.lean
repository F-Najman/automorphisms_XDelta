import Paper60.CMBridgeWork.ThetaPrimeSquare
import TauCeti.RingTheory.Ideal.Norm.AbsNorm

/-! # The theta coefficient recurrence at all rational primes

The coefficient of index `pn` is a sum over ideals divisible by at least one
prime above `p`. At split primes inclusion-exclusion removes the double
counted ideals, precisely those divisible by `(p)`. At inert primes those
are all the ideals in the sum.
-/

namespace Paper60.CMBridgeWork.IdealCharacters

open NumberField Ideal CMThetaForms TauCeti
open scoped NumberField

noncomputable section

variable {K : Type*} [Field K] [NumberField K]
variable {σ : K →+* ℂ} {f : Ideal (𝓞 K)}

private def normFiber (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Finset (Ideal (𝓞 K)) :=
  (Ring.HasFiniteQuotients.finite_absNorm_eq n).toFinset

private theorem mem_normFiber {n : ℕ} {I : Ideal (𝓞 K)} :
    I ∈ normFiber K n ↔ absNorm I = n :=
  Set.Finite.mem_toFinset _

private theorem coeff_eq_normFiber (ξ : HeckeChar K σ f) (n : ℕ) :
    thetaCoeff ξ n = ∑ I ∈ normFiber K n, ξ.toFun I := by
  unfold thetaCoeff
  exact finsum_cond_eq_sum_of_cond_iff ξ.toFun (fun {_} _ ↦ mem_normFiber.symm)

open scoped Classical in
private def normMultiples (P : Ideal (𝓞 K)) (n : ℕ) :=
  (normFiber K n).filter (P ∣ ·)

private theorem mem_normMultiples {n : ℕ} {I P : Ideal (𝓞 K)} :
    I ∈ normMultiples P n ↔ absNorm I = n ∧ P ∣ I := by
  classical
  rw [normMultiples, Finset.mem_filter, mem_normFiber]

/-- Multiplication by a fixed nonzero ideal parametrizes the multiples of that ideal
in the required norm fiber. -/
private theorem sum_normMultiples (ξ : HeckeChar K σ f) (P : Ideal (𝓞 K))
    {m : ℕ} (hm : m ≠ 0) (hP : absNorm P = m) (n : ℕ) :
    ∑ I ∈ normMultiples P (m * n), ξ.toFun I = ξ.toFun P * thetaCoeff ξ n := by
  have hP0 : P ≠ 0 := by
    intro e
    rw [e, Ideal.zero_eq_bot, absNorm_bot] at hP
    exact hm hP.symm
  rw [coeff_eq_normFiber, Finset.mul_sum]
  symm
  refine Finset.sum_bij (fun I _ ↦ P * I) (fun I hI ↦ ?_)
    (fun I _ J _ h ↦ mul_left_cancel₀ hP0 h) ?_ (fun I _ ↦ (ξ.map_mul P I).symm)
  · rw [mem_normMultiples, map_mul, hP, mem_normFiber.mp hI]
    exact ⟨rfl, dvd_mul_right _ _⟩
  · intro J hJ
    obtain ⟨hj, I, rfl⟩ := mem_normMultiples.mp hJ
    rw [map_mul, hP] at hj
    exact ⟨I, mem_normFiber.mpr (mul_left_cancel₀ hm hj), rfl⟩

private theorem sum_normMultiples_sq (ξ : HeckeChar K σ f) (P : Ideal (𝓞 K))
    {p : ℕ} (hp : p.Prime) (hP : absNorm P = p ^ 2) (n : ℕ) :
    ∑ I ∈ normMultiples P (p * n), ξ.toFun I =
      if p ∣ n then ξ.toFun P * thetaCoeff ξ (n / p) else 0 := by
  split_ifs with h
  · obtain ⟨k, rfl⟩ := h
    rw [Nat.mul_div_cancel_left _ hp.pos, ← mul_assoc, ← pow_two]
    exact sum_normMultiples ξ P (pow_ne_zero _ hp.ne_zero) hP k
  · apply Finset.sum_eq_zero
    intro I hI
    obtain ⟨hi, hd⟩ := mem_normMultiples.mp hI
    have hh := map_dvd absNorm hd
    rw [hP, hi, pow_two] at hh
    exact (h (Nat.dvd_of_mul_dvd_mul_left hp.pos hh)).elim

private theorem exists_over_of_mem_normFiber {p n : ℕ} (hp : p.Prime)
    {I : Ideal (𝓞 K)} (hi : I ∈ normFiber K (p * n)) :
    ∃ R : Ideal (𝓞 K), R.IsMaximal ∧ span {(p : 𝓞 K)} ≤ R ∧ R ∣ I := by
  obtain ⟨R, hR, hRz, hRI⟩ := Ideal.exists_isMaximal_dvd_of_dvd_absNorm' hp I
    (by rw [mem_normFiber.mp hi]; exact dvd_mul_right _ _)
  refine ⟨R, hR, (span_singleton_le_iff_mem _).mpr ?_, hRI⟩
  have hmem : (p : ℤ) ∈ R.under ℤ := by rw [hRz]; exact Ideal.subset_span (by simp)
  simpa only [map_natCast] using (Ideal.mem_under ℤ R).mp hmem

private theorem maximal_of_prime_norm {P : Ideal (𝓞 K)} (hP : P.IsPrime)
    {m : ℕ} (hN : absNorm P = m) (hm : m ≠ 0) : P.IsMaximal :=
  hP.isMaximal (absNorm_eq_zero_iff.not.mp (hN.trans_ne hm))

private theorem sum_single_prime (ξ : HeckeChar K σ f) {p : ℕ} (hp : p.Prime)
    (P : Ideal (𝓞 K)) (hP : P.IsMaximal)
    (hall : ∀ R : Ideal (𝓞 K), R.IsMaximal → span {(p : 𝓞 K)} ≤ R → P ≤ R) (n : ℕ) :
    thetaCoeff ξ (p * n) = ∑ I ∈ normMultiples P (p * n), ξ.toFun I := by
  rw [coeff_eq_normFiber]
  apply Finset.sum_congr _ fun _ _ ↦ rfl
  ext I
  rw [mem_normMultiples]
  refine ⟨fun hi ↦ ⟨mem_normFiber.mp hi, ?_⟩, fun h ↦ mem_normFiber.mpr h.1⟩
  obtain ⟨R,hR,hr,hRI⟩ := exists_over_of_mem_normFiber hp hi
  rwa [hP.eq_of_le hR.ne_top (hall R hR hr)]

open scoped Classical in
private theorem sum_split_prime (ξ : HeckeChar K σ f) {p : ℕ} (hp : p.Prime)
    (P Q : Ideal (𝓞 K)) (hP : P.IsMaximal) (hQ : Q.IsMaximal) (hne : P ≠ Q)
    (hprincipal : span {(p : 𝓞 K)} = P * Q) (n : ℕ) :
    thetaCoeff ξ (p * n) + ∑ I ∈ normMultiples (P * Q) (p * n), ξ.toFun I =
      (∑ I ∈ normMultiples P (p * n), ξ.toFun I) +
      (∑ I ∈ normMultiples Q (p * n), ξ.toFun I) := by
  have cop : IsCoprime P Q := by
    apply Ideal.isCoprime_iff_sup_eq.mpr
    by_contra h
    exact hne ((hP.eq_of_le h le_sup_left).trans (hQ.eq_of_le h le_sup_right).symm)
  have he : normFiber K (p * n) = normMultiples P (p * n) ∪ normMultiples Q (p * n) := by
    ext I
    rw [Finset.mem_union, mem_normMultiples, mem_normMultiples, ← and_or_left]
    refine ⟨fun hi ↦ ⟨mem_normFiber.mp hi, ?_⟩, fun h ↦ mem_normFiber.mpr h.1⟩
    obtain ⟨R,hR,hr,hRI⟩ := exists_over_of_mem_normFiber hp hi
    rw [hprincipal, hR.isPrime.mul_le] at hr
    rcases hr with h | h
    · exact Or.inl (by rwa [hP.eq_of_le hR.ne_top h])
    · exact Or.inr (by rwa [hQ.eq_of_le hR.ne_top h])
  have hi : normMultiples (P * Q) (p * n) =
      normMultiples P (p * n) ∩ normMultiples Q (p * n) := by
    ext I
    rw [Finset.mem_inter, mem_normMultiples, mem_normMultiples, mem_normMultiples]
    exact ⟨fun h ↦ ⟨⟨h.1,dvd_of_mul_right_dvd h.2⟩,⟨h.1,dvd_of_mul_left_dvd h.2⟩⟩,
      fun h ↦ ⟨h.1.1,cop.mul_dvd h.1.2 h.2.2⟩⟩
  rw [coeff_eq_normFiber, he, hi, Finset.sum_union_inter]

/-- **The theta coefficient relation at every prime and every index.** No
modularity, primitivity or coprimality hypotheses are required. -/
theorem thetaCoeff_prime_mul {D p : ℕ} (hK : Module.finrank ℚ K = 2)
    (hd : discr K = -(D : ℤ)) (ξ : HeckeChar K σ f) (hp : p.Prime) (n : ℕ) :
    thetaCoeff ξ (p * n) = thetaCoeff ξ p * thetaCoeff ξ n -
      if p ∣ n then (kroneckerSym (-(D : ℤ)) p : ℂ) * ξ.toFun (span {(p : 𝓞 K)}) *
        thetaCoeff ξ (n / p) else 0 := by
  rcases kroneckerSym_trichotomy (-(D : ℤ)) p with hram | hsplit | hinert
  · obtain ⟨P,hP,hNP,hpP⟩ := ramified_prime_ideal hK hd hp
      (by simp [DimensionBridge.splitType, hram])
    have hS := sum_single_prime ξ hp P (maximal_of_prime_norm hP hNP hp.ne_zero)
      (fun R hR h ↦ by rwa [hpP,pow_two,hR.isPrime.mul_le,or_self_iff] at h) n
    rw [hS, sum_normMultiples ξ P hp.ne_zero hNP, thetaCoeff_ramified_prime ξ hp P hP hNP hpP]
    simp [hram]
  · obtain ⟨P,Q,hP,hQ,hne,hNP,hNQ,hpPQ⟩ := split_prime_ideals hK hd hp
      (by simp [DimensionBridge.splitType, hsplit])
    have hS := sum_split_prime ξ hp P Q (maximal_of_prime_norm hP hNP hp.ne_zero)
      (maximal_of_prime_norm hQ hNQ hp.ne_zero) hne hpPQ n
    have hN : absNorm (P * Q) = p ^ 2 := by rw [map_mul,hNP,hNQ,pow_two]
    rw [sum_normMultiples ξ P hp.ne_zero hNP, sum_normMultiples ξ Q hp.ne_zero hNQ,
      sum_normMultiples_sq ξ _ hp hN] at hS
    rw [thetaCoeff_split_prime ξ hp P Q hP hQ hne hNP hNQ hpPQ, add_mul, hpPQ, hsplit,
      Int.cast_one, one_mul, eq_sub_iff_add_eq]
    exact hS
  · obtain ⟨hP,hNP⟩ := inert_prime_ideal hK hd hp
      (by simp [DimensionBridge.splitType, hinert])
    have hS := sum_single_prime ξ hp _ (maximal_of_prime_norm hP hNP (pow_ne_zero _ hp.ne_zero))
      (fun _ _ h ↦ h) n
    rw [hS, sum_normMultiples_sq ξ _ hp hNP, thetaCoeff_inert_prime ξ hp hP hNP, hinert]
    split_ifs <;> simp

end

end Paper60.CMBridgeWork.IdealCharacters
