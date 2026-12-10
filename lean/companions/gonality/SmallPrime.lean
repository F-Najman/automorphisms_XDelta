import Paper60.Levels

/-! The point-count comparisons for the small good primes in Proposition 7.1. -/

namespace Paper60.GonalityBridge

open Levels

private theorem pointCount_of_le_seven {ell m : ℕ} (hprime : ell.Prime) (hell : ell ≤ 7)
    (hm : 200 * (ell + 1) < m) :
    24 * (ell + 1) * (ell ^ 2 + 1) < m * (ell - 1) := by
  have hcomparison : 24 * (ell ^ 2 + 1) ≤ 200 * (ell - 1) := by
    have htwo := hprime.two_le
    interval_cases ell <;> norm_num at *
  calc
    24 * (ell + 1) * (ell ^ 2 + 1) = (ell + 1) * (24 * (ell ^ 2 + 1)) := by ring
    _ ≤ (ell + 1) * (200 * (ell - 1)) := Nat.mul_le_mul_left _ hcomparison
    _ = (200 * (ell + 1)) * (ell - 1) := by ring
    _ < m * (ell - 1) := Nat.mul_lt_mul_of_pos_right hm (by have := hprime.two_le; omega)

private theorem small_prime_le_seven_or_eq_eleven {ell : ℕ} (hprime : ell.Prime)
    (hell : ell ≤ 11) : ell ≤ 7 ∨ ell = 11 := by
  by_cases h : ell ≤ 7
  · exact Or.inl h
  · have hlo : 8 ≤ ell := by omega
    interval_cases ell <;> norm_num at *

/-- If 11 is the least good prime, every prime below 11 divides the level. -/
theorem dvd_of_leastMissingPrime_eq_eleven {N : ℕ} (hN : N ≠ 0)
    (hell : leastMissingPrime N = 11) : 210 ∣ N := by
  have h2 := dvd_of_prime_lt_leastMissingPrime hN Nat.prime_two (by omega)
  have h3 := dvd_of_prime_lt_leastMissingPrime hN Nat.prime_three (by omega)
  have h5 := dvd_of_prime_lt_leastMissingPrime hN Nat.prime_five (by omega)
  have h7 := dvd_of_prime_lt_leastMissingPrime hN Nat.prime_seven (by omega)
  have h6 := (show Nat.Coprime 2 3 by decide).mul_dvd_of_dvd_of_dvd h2 h3
  have h30 := (show Nat.Coprime 6 5 by decide).mul_dvd_of_dvd_of_dvd h6 h5
  exact (show Nat.Coprime 30 7 by decide).mul_dvd_of_dvd_of_dvd h30 h7

/-- A lower bound for Dedekind psi from the four prime divisors of 210. -/
theorem psi_of_210_dvd {N : ℕ} (hN : N ≠ 0) (hdvd : 210 ∣ N) :
    576 * N ≤ 210 * psi N := by
  have hsubset : (210 : ℕ).primeFactors ⊆ N.primeFactors := by
    intro p hp
    obtain ⟨hprime, hpdvd, _⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.mem_primeFactors.mpr ⟨hprime, hpdvd.trans hdvd, hN⟩
  have hp :
      (∏ p ∈ (210 : ℕ).primeFactors, (1 + 1 / (p : ℚ))) ≤
        ∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ)) := by
    rw [← Finset.prod_sdiff hsubset]
    apply le_mul_of_one_le_left (by positivity)
    generalize N.primeFactors \ (210 : ℕ).primeFactors = S
    induction S using Finset.induction_on with
    | empty => simp
    | insert p S hp ih =>
      rw [Finset.prod_insert hp]
      exact one_le_mul_of_one_le_of_one_le (le_add_of_nonneg_right (by positivity)) ih
  have h210 : psi 210 = 576 := by decide +kernel
  have hcast210 := psi_eq_rational_product (n := 210) (by decide)
  rw [h210] at hcast210
  have hcastN := psi_eq_rational_product hN
  have hscaled := mul_le_mul_of_nonneg_left hp (show 0 ≤ (210 : ℚ) * N by positivity)
  have hscaled' : (576 : ℚ) * N ≤ 210 * (psi N : ℚ) := by
    calc
      (576 : ℚ) * N = ((210 : ℚ) *
          (∏ p ∈ (210 : ℕ).primeFactors, (1 + 1 / (p : ℚ)))) * N := by
        exact congrArg (fun x : ℚ => x * N) hcast210
      _ = ((210 : ℚ) * N) *
          (∏ p ∈ (210 : ℕ).primeFactors, (1 + 1 / (p : ℚ))) := by ac_rfl
      _ ≤ ((210 : ℚ) * N) * (∏ p ∈ N.primeFactors, (1 + 1 / (p : ℚ))) := hscaled
      _ = 210 * (psi N : ℚ) := by
        rw [hcastN, mul_assoc]
  exact_mod_cast hscaled'

/-- For levels above 500 and index at least two, the least good prime at most 11
gives the strict point-count comparison, except for level 630 at index two. -/
theorem pointCount_of_level_gt_500 {N i : ℕ} (hN : 500 < N) (hi : 2 ≤ i)
    (hell : leastMissingPrime N ≤ 11) (hex : N ≠ 630 ∨ 3 ≤ i) :
    24 * (leastMissingPrime N + 1) * (leastMissingPrime N ^ 2 + 1) <
      (i * psi N) * (leastMissingPrime N - 1) := by
  have hN0 : N ≠ 0 := by omega
  have hprime := (leastMissingPrime_spec hN0).1
  rcases small_prime_le_seven_or_eq_eleven hprime hell with hle | heq
  · apply pointCount_of_le_seven hprime hle
    have hl := (lemma7_2b hN).1
    have hiψ := Nat.mul_le_mul_right (psi N) hi
    omega
  · have hdvd := dvd_of_leastMissingPrime_eq_eleven hN0 heq
    have hψ := psi_of_210_dvd hN0 hdvd
    obtain ⟨k, hk⟩ := hdvd
    rw [heq]
    norm_num
    by_cases h630 : N = 630
    · have h3 := hex.resolve_left (not_not_intro h630)
      have hiψ := Nat.mul_le_mul_right (psi N) h3
      omega
    · have h840 : 840 ≤ N := by omega
      have hiψ := Nat.mul_le_mul_right (psi N) hi
      omega

/-- At index at least four, the least good prime at most 11 gives the strict
point-count comparison above 200 away from level 210. -/
theorem pointCount_of_level_gt_200 {N i : ℕ} (hN : 200 < N) (h210 : N ≠ 210)
    (hi : 4 ≤ i) (hell : leastMissingPrime N ≤ 11) :
    24 * (leastMissingPrime N + 1) * (leastMissingPrime N ^ 2 + 1) <
      (i * psi N) * (leastMissingPrime N - 1) := by
  by_cases h500 : 500 < N
  · exact pointCount_of_level_gt_500 h500 (by omega) hell (Or.inr (by omega))
  have hN0 : N ≠ 0 := by omega
  have hprime := (leastMissingPrime_spec hN0).1
  have hiψ := Nat.mul_le_mul_right (psi N) hi
  rcases small_prime_le_seven_or_eq_eleven hprime hell with hle | heq
  · apply pointCount_of_le_seven hprime hle
    have hl := lemma7_2c hN (by omega) h210
    omega
  · have hdvd := dvd_of_leastMissingPrime_eq_eleven hN0 heq
    have hψ := psi_of_210_dvd hN0 hdvd
    obtain ⟨k, hk⟩ := hdvd
    have h420 : 420 ≤ N := by omega
    rw [heq]
    norm_num
    omega

/-- At level 210 the point-count comparison is already strict from index seven. -/
theorem pointCount_level_210 {i : ℕ} (hi : 7 ≤ i) :
    24 * (leastMissingPrime 210 + 1) * (leastMissingPrime 210 ^ 2 + 1) <
      (i * psi 210) * (leastMissingPrime 210 - 1) := by
  have hp : leastMissingPrime 210 = 11 := by decide +kernel
  have hψ : psi 210 = 576 := by decide +kernel
  rw [hp, hψ]
  norm_num
  omega

/-- The excluded index-two case at level 630 fails the point-count comparison
but satisfies the stronger Abramovich comparison for the same threshold. -/
theorem level_630_index_two :
    (2 * psi 630) * (leastMissingPrime 630 - 1) ≤
      24 * (leastMissingPrime 630 + 1) * (leastMissingPrime 630 ^ 2 + 1) ∧
      1600 * (leastMissingPrime 630 + 1) < 7 * (2 * psi 630) := by decide +kernel

end Paper60.GonalityBridge
