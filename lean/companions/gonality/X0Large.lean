import LargePrime
import SmallPrime

/-!
# Comparing the good-prime and Abramovich tests for `X₀(N)`

For levels above 500 where the numerical Abramovich test succeeds, the
good-prime test also succeeds except at levels 1050 and 1260.
-/

namespace Paper60.Levels

private theorem goodPrime_smallPrime (p v : ℕ) (hp : p.Prime) (hle : p ≤ 7)
    (h : 1600 * (p + 1) < 7 * v) :
    24 * (p + 1) * (p ^ 2 + 1) < v * (p - 1) := by
  interval_cases p <;> norm_num at hp <;> norm_num at h ⊢ <;> omega

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem goodPrime_eleven_multiples :
    ((List.range' 3 14).all fun k =>
      decide (leastMissingPrime (210 * k) = 11 → 19200 < 7 * psi (210 * k) →
        210 * k ≠ 1050 → 210 * k ≠ 1260 → goodPrimeGonalityBound (210 * k) 11)) = true := by
  decide +kernel

/-- Above level 500, the numerical Abramovich test for `X₀(N)` implies the
good-prime comparison outside levels 1050 and 1260. -/
theorem goodPrimeGonalityBound_of_abramovich {n : ℕ} (hn : 500 < n)
    (h : 1600 * (leastMissingPrime n + 1) < 7 * psi n) (h1050 : n ≠ 1050) (h1260 : n ≠ 1260) :
    goodPrimeGonalityBound n (leastMissingPrime n) := by
  have hn0 : n ≠ 0 := by omega
  by_cases hlarge : 13 ≤ leastMissingPrime n
  · exact goodPrimeGonalityBound_of_leastMissingPrime_ge_thirteen hn0 hlarge
  · have hsmall (p : ℕ) (hp : p.Prime) (hlt : p < 13) : p ≤ 7 ∨ p = 11 := by
      interval_cases p <;> norm_num at hp <;> norm_num
    rcases hsmall _ (leastMissingPrime_spec hn0).1 (by omega) with hle | hell
    · exact goodPrime_smallPrime _ _ (leastMissingPrime_spec hn0).1 hle h
    · rw [hell]
      by_cases hN : 3514 ≤ n
      · have hpsi := le_psi hn0
        unfold goodPrimeGonalityBound
        rw [hell]
        norm_num
        omega
      · obtain ⟨k, rfl⟩ := GonalityBridge.dvd_of_leastMissingPrime_eq_eleven hn0 hell
        have hk : k ∈ List.range' 3 14 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
        exact of_decide_eq_true ((List.all_eq_true.mp goodPrime_eleven_multiples) k hk)
          hell (by simpa [hell] using h) h1050 h1260

set_option maxRecDepth 10000 in
/-- Each exceptional level passes the numerical Abramovich test and fails the
good-prime comparison at its least good prime. -/
theorem x0_goodPrime_numeric_exceptions {n : ℕ} (hn : n = 1050 ∨ n = 1260) :
    1600 * (leastMissingPrime n + 1) < 7 * psi n ∧
      ¬goodPrimeGonalityBound n (leastMissingPrime n) := by
  rcases hn with rfl | rfl <;> decide +kernel

end Paper60.Levels
