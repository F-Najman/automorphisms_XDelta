import Paper60.Levels

/-!
# The good-prime estimate in the scan of Proposition 7.1(c)

The arithmetic test compares the good-prime lower bound for gonality with
`2 * (leastMissingPrime n + 1)`. The threshold stays fixed when the prime varies.
-/

namespace Paper60.Levels

/-- The good-prime estimate exceeds the scan threshold after clearing denominators. -/
def goodPrimeGonalityBound (n p : ℕ) : Prop :=
  24 * (leastMissingPrime n + 1) * (p ^ 2 + 1) < psi n * (p - 1)

instance (n p : ℕ) : Decidable (goodPrimeGonalityBound n p) := by
  unfold goodPrimeGonalityBound
  infer_instance

/-- The levels where the good-prime estimate at the least good prime fails. -/
def goodPrimeGonalityExceptions : List ℕ :=
  [510, 540, 570, 600, 630, 840]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- The good-prime test alone has the same six failures as the combined test in
`combinedGonalityBound_exceptions`, which also allows the Abramovich estimate. -/
theorem goodPrimeGonalityBound_exceptions :
    scanX0Levels.filter (fun n => decide (¬goodPrimeGonalityBound n (leastMissingPrime n))) =
      goodPrimeGonalityExceptions := by
  decide +kernel

/-- On integers at least two, the ratio `(p ^ 2 + 1) / (p - 1)` is increasing
in the weak sense. The cross-products are stated in natural numbers. -/
private theorem goodPrime_cross_mul_le {ell p : ℕ} (hell : 2 ≤ ell) (hle : ell ≤ p) :
    (ell ^ 2 + 1) * (p - 1) ≤ (p ^ 2 + 1) * (ell - 1) := by
  rcases eq_or_lt_of_le hle with rfl | hlt
  · exact le_rfl
  have hell' : 1 ≤ ell := by omega
  have hp' : 1 ≤ p := by omega
  apply Int.ofNat_le.mp
  push_cast [Nat.cast_sub hell', Nat.cast_sub hp']
  have hdiff : 0 ≤ (p : ℤ) - ell := by omega
  have hprod : 0 ≤ ((ell : ℤ) - 1) * ((p : ℤ) - 1) - 2 := by
    have h₁ : 1 ≤ (ell : ℤ) - 1 := by omega
    have h₂ : 2 ≤ (p : ℤ) - 1 := by omega
    have h := mul_le_mul h₁ h₂ (by omega : 0 ≤ (2 : ℤ)) (by omega : 0 ≤ (ell : ℤ) - 1)
    linarith
  calc
    ((ell : ℤ) ^ 2 + 1) * (p - 1) ≤
        ((ell : ℤ) ^ 2 + 1) * (p - 1) +
          ((p : ℤ) - ell) * (((ell : ℤ) - 1) * ((p : ℤ) - 1) - 2) :=
      le_add_of_nonneg_right (mul_nonneg hdiff hprod)
    _ = ((p : ℤ) ^ 2 + 1) * (ell - 1) := by ring

/-- If any good prime gives the strict comparison, the least good prime gives it. -/
theorem goodPrimeGonalityBound_leastMissingPrime {n p : ℕ} (hn : n ≠ 0)
    (hp : p.Prime) (hgood : ¬p ∣ n) (h : goodPrimeGonalityBound n p) :
    goodPrimeGonalityBound n (leastMissingPrime n) := by
  let ell := leastMissingPrime n
  let threshold := 24 * (ell + 1)
  have hell : 2 ≤ ell := (leastMissingPrime_spec hn).1.two_le
  have hle : ell ≤ p :=
    le_of_not_gt fun hlt => hgood (dvd_of_prime_lt_leastMissingPrime hn hp hlt)
  have hcross := Nat.mul_le_mul_left threshold (goodPrime_cross_mul_le hell hle)
  change threshold * (p ^ 2 + 1) < psi n * (p - 1) at h
  change threshold * (ell ^ 2 + 1) < psi n * (ell - 1)
  apply Nat.lt_of_mul_lt_mul_left (a := p - 1)
  calc
    (p - 1) * (threshold * (ell ^ 2 + 1)) ≤ (ell - 1) * (threshold * (p ^ 2 + 1)) := by
      simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hcross
    _ < (ell - 1) * (psi n * (p - 1)) := Nat.mul_lt_mul_of_pos_left h (by omega)
    _ = (p - 1) * (psi n * (ell - 1)) := by ac_rfl

/-- Exactly the scanned levels outside the six exceptions admit a good prime whose
estimate exceeds the threshold determined by the least good prime. -/
theorem exists_goodPrimeGonalityBound_iff {n : ℕ} (hn : n ∈ scanX0Levels) :
    (∃ p, p.Prime ∧ (¬p ∣ n) ∧ goodPrimeGonalityBound n p) ↔
      n ∉ goodPrimeGonalityExceptions := by
  have hn0 : n ≠ 0 := by
    have := ((mem_scanX0Levels_iff n).mp hn).1
    omega
  have hfail : n ∈ goodPrimeGonalityExceptions ↔
      ¬goodPrimeGonalityBound n (leastMissingPrime n) := by
    rw [← goodPrimeGonalityBound_exceptions, List.mem_filter, decide_eq_true_eq]
    exact and_iff_right hn
  constructor
  · rintro ⟨p, hp, hgood, hbound⟩ hmem
    exact hfail.mp hmem (goodPrimeGonalityBound_leastMissingPrime hn0 hp hgood hbound)
  · intro hnexc
    exact ⟨leastMissingPrime n, (leastMissingPrime_spec hn0).1, (leastMissingPrime_spec hn0).2,
      not_not.mp (mt hfail.mpr hnexc)⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
/-- After retaining the six failures of the good-prime estimate and all scan entries
from the CM exception list, these are exactly the levels left in Remark 7.3. -/
theorem goodPrime_retained_levels :
    (scanX0Levels.filter fun n => decide (n ∈ goodPrimeGonalityExceptions ∨ n ∈ exactLevels)) =
      [504, 510, 540, 570, 600, 630, 720, 840, 567, 640, 756, 784, 800, 900, 972, 1080, 1440, 3072, 6912] := by decide +kernel

end Paper60.Levels
