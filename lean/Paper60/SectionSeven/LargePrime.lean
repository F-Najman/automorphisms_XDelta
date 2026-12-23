import Paper60.Levels

/-!
# The good-prime estimate at large least good primes

The primorial comparison grows quadratically by Bertrand's postulate. This
suffices for the estimate against the threshold `2 * (leastMissingPrime n + 1)`.
-/

namespace Paper60.Levels

/-- The good-prime estimate exceeds the scan threshold after clearing denominators. -/
def goodPrimeGonalityBound (n p : ℕ) : Prop :=
  24 * (leastMissingPrime n + 1) * (p ^ 2 + 1) < psi n * (p - 1)

instance (n p : ℕ) : Decidable (goodPrimeGonalityBound n p) := by
  unfold goodPrimeGonalityBound
  infer_instance

open Finset
open scoped BigOperators

private def primesBelow (p : ℕ) : Finset ℕ :=
  (range p).filter Nat.Prime

private def primorialPsi (p : ℕ) : ℕ :=
  ∏ q ∈ primesBelow p, (q + 1)

private theorem primorialPsi_le_psi {n : ℕ} (hn : n ≠ 0) :
    primorialPsi (leastMissingPrime n) ≤ psi n := by
  unfold primorialPsi psi
  have hsubset : primesBelow (leastMissingPrime n) ⊆ n.primeFactors := by
    intro p hp
    obtain ⟨hlt, hprime⟩ := Finset.mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr
      ⟨hprime, dvd_of_prime_lt_leastMissingPrime hn hprime (Finset.mem_range.mp hlt), hn⟩
  apply (Finset.prod_le_prod_of_subset_of_one_le hsubset ?_).trans
  · apply Finset.prod_le_prod
    intro p hp
    have := (Nat.prime_of_mem_primeFactors hp).pos
    exact le_mul_of_one_le_left' (Nat.one_le_pow _ _ this)
  · intro p _ _
    omega

private theorem primorialPsi_large_prime (p : ℕ) (hlarge : 13 ≤ p) :
    32 * (p + 1) ^ 2 < primorialPsi p := by
  induction p using Nat.strong_induction_on with
  | ind p ih =>
    by_cases hbase : p = 13
    · subst p
      decide +kernel
    · let S := primesBelow p
      have h13 : 13 ∈ S := Finset.mem_filter.mpr
        ⟨Finset.mem_range.mpr (by omega), by decide⟩
      have hS : S.Nonempty := ⟨13, h13⟩
      let q := S.max' hS
      have hq : q ∈ S := Finset.max'_mem S hS
      obtain ⟨hq_lt, hq_prime⟩ := Finset.mem_filter.mp hq
      have hqp : q < p := Finset.mem_range.mp hq_lt
      have hq13 : 13 ≤ q := Finset.le_max' S 13 h13
      obtain ⟨r, hr_prime, hqr, hr_le⟩ :=
        Nat.exists_prime_lt_and_le_two_mul q hq_prime.ne_zero
      have hpr : p ≤ r := by
        by_contra! hrp
        have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hrp, hr_prime⟩
        exact (not_lt_of_ge (Finset.le_max' S r hrS)) hqr
      have hp_le : p ≤ 2 * q := hpr.trans hr_le
      have hsplit : primesBelow p = insert q (primesBelow q) := by
        ext t
        simp only [primesBelow, Finset.mem_filter, Finset.mem_range, Finset.mem_insert]
        constructor
        · intro ⟨htp, htprime⟩
          have hts : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htp, htprime⟩
          rcases lt_or_eq_of_le (Finset.le_max' S t hts) with htq | heq
          · exact Or.inr ⟨htq, htprime⟩
          · exact Or.inl heq
        · rintro (rfl | ⟨htq, htprime⟩)
          · exact ⟨hqp, hq_prime⟩
          · exact ⟨htq.trans hqp, htprime⟩
      have hq_not_mem : q ∉ primesBelow q := by simp [primesBelow]
      rw [primorialPsi, hsplit, Finset.prod_insert hq_not_mem]
      have hprev := ih q hqp hq13
      have hlinear : p + 1 ≤ 2 * (q + 1) := by omega
      have hfour : 4 ≤ q + 1 := by omega
      calc
        32 * (p + 1) ^ 2 ≤ 32 * (2 * (q + 1)) ^ 2 := by gcongr
        _ = 4 * (32 * (q + 1) ^ 2) := by ring
        _ ≤ (q + 1) * (32 * (q + 1) ^ 2) := by gcongr
        _ < (q + 1) * primorialPsi q := Nat.mul_lt_mul_of_pos_left hprev (by omega)

/-- For a least good prime at least 13, the good-prime estimate already clears the
gonality threshold using the index `psi n` of `Gamma0 n`. -/
theorem goodPrimeGonalityBound_of_leastMissingPrime_ge_thirteen {n : ℕ} (hn : n ≠ 0)
    (h : 13 ≤ leastMissingPrime n) :
    goodPrimeGonalityBound n (leastMissingPrime n) := by
  let p := leastMissingPrime n
  have hgrowth : 32 * (p + 1) ^ 2 < psi n :=
    (primorialPsi_large_prime p h).trans_le (primorialPsi_le_psi hn)
  have hp13 : 13 ≤ p := h
  have hpos : 0 < p - 1 := by omega
  have hcancel : p - 1 + 1 = p := by omega
  have hquad : 24 * (p ^ 2 + 1) ≤ 32 * ((p + 1) * (p - 1)) := by
    have hmul := congrArg (fun x : ℕ => x * (p + 1)) hcancel
    have hsq : 13 ^ 2 ≤ p ^ 2 := by gcongr
    nlinarith only [hmul, hsq]
  change 24 * (p + 1) * (p ^ 2 + 1) < psi n * (p - 1)
  calc
    24 * (p + 1) * (p ^ 2 + 1) = (p + 1) * (24 * (p ^ 2 + 1)) := by ring
    _ ≤ (p + 1) * (32 * ((p + 1) * (p - 1))) := by gcongr
    _ = (p - 1) * (32 * (p + 1) ^ 2) := by ring
    _ < (p - 1) * psi n := Nat.mul_lt_mul_of_pos_left hgrowth hpos
    _ = psi n * (p - 1) := Nat.mul_comm _ _

end Paper60.Levels
