import Paper60.FullScanTargets
import Paper60.FullScanWork.Tails

/-! # Stage `Finite`

The real candidate set `{n | 2 ≤ n ∧ 1 ≤ G n}` is finite.

Proof.  By `Tails`, every candidate `n` has all exponents `< 60`, and every prime factor `p ≥ 11`
satisfies `p ≤ p^{e_p} ≤ 10^40`.  The small primes `2, 3, 5, 7` are trivially `≤ 10^40`.
Hence every prime factor of `n` is at most `P = 10^40`, so it divides `P!`, and comparing
factorizations gives `n ∣ (P!)^59`.  The candidate set therefore lies in the finite set of
divisors of the nonzero number `(P!)^59`. -/

namespace Paper60.FullScanWork.Finite

open Paper60.FullScanSpec

/-- A nonzero `n` with all prime factors `≤ P` and all exponents `< 60` divides `(P!)^59`. -/
theorem dvd_factorial_pow (P : ℕ) {n : ℕ} (hn0 : n ≠ 0)
    (h : ∀ p ∈ n.primeFactors, p ≤ P ∧ n.factorization p < 60) :
    n ∣ (Nat.factorial P) ^ 59 := by
  have hF0 : Nat.factorial P ≠ 0 := Nat.factorial_ne_zero P
  have hB0 : (Nat.factorial P) ^ 59 ≠ 0 := pow_ne_zero _ hF0
  rw [← Nat.factorization_le_iff_dvd hn0 hB0, Finsupp.le_iff]
  intro p hp
  rw [Nat.support_factorization] at hp
  have hprime := Nat.prime_of_mem_primeFactors hp
  obtain ⟨hpP, h60⟩ := h p hp
  have hpos : 0 < (Nat.factorial P).factorization p :=
    hprime.factorization_pos_of_dvd hF0 (Nat.dvd_factorial hprime.pos hpP)
  rw [Nat.factorization_pow, Finsupp.smul_apply, smul_eq_mul]
  omega

/-- Every prime factor of a real candidate is at most `10^40` (small primes included). -/
theorem prime_le {n p : ℕ} (hn : n ∈ candidates) (hp : p ∈ n.primeFactors) : p ≤ 10 ^ 40 := by
  have hprime := Nat.prime_of_mem_primeFactors hp
  have hn0 : n ≠ 0 := by have := hn.1; omega
  have he1 : 1 ≤ n.factorization p :=
    hprime.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp)
  rcases Nat.lt_or_ge p 11 with h | h
  · exact le_trans h.le (by norm_num)
  · calc p = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ n.factorization p := Nat.pow_le_pow_right hprime.pos he1
      _ ≤ 10 ^ 40 := (Tails.result n hn p hp).2 h

/-- Every real candidate divides `((10^40)!)^59`. -/
theorem dvd_bound {n : ℕ} (hn : n ∈ candidates) : n ∣ (Nat.factorial (10 ^ 40)) ^ 59 := by
  have hn0 : n ≠ 0 := by have := hn.1; omega
  exact dvd_factorial_pow (10 ^ 40) hn0
    (fun p hp => ⟨prime_le hn hp, (Tails.result n hn p hp).1⟩)

theorem result : Paper60.FullScanSpec.Goal.Finite := by
  have hB0 : (Nat.factorial (10 ^ 40)) ^ 59 ≠ 0 := pow_ne_zero _ (Nat.factorial_ne_zero _)
  refine (Nat.divisors ((Nat.factorial (10 ^ 40)) ^ 59)).finite_toSet.subset ?_
  intro n hn
  rw [Finset.mem_coe, Nat.mem_divisors]
  exact ⟨dvd_bound hn, hB0⟩

end Paper60.FullScanWork.Finite
