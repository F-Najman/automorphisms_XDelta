import Paper60.SectionSeven.LargePrime
import Paper60.SectionSeven.SmallLevels
import Paper60.CharacterHeckeWork.ResidualTraceAssembly.Result

/-!
# The two numerical tests of Proposition 4.1 above level 500

At the least good prime the point-count estimate misses eight levels for Γ₀,
one level at index two, and no higher indices. The strict trace inequality
covers all eight levels and passes from Γ₀ to every intermediate group.
-/

namespace Paper60.SectionSeven

open Levels CharacterHeckeWork CharacterHeckeWork.ResidualTraceAssembly

def largeTraceLevels : List ℕ := [510, 540, 570, 600, 630, 840, 1050, 1260]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smallPrimeScan :
    ((List.range' 501 3013).filter fun n => decide (¬ pointCountBound n 1)) =
      largeTraceLevels := by
  decide +kernel

/-- At primes up to 11 the worst threshold for ψ is 3513.6. For larger
primes, use the product over all smaller primes dividing the level. -/
theorem pointCountBound_of_ge_3514 {n : ℕ} (hn : 3514 ≤ n) : pointCountBound n 1 := by
  have hn0 : n ≠ 0 := by omega
  by_cases h : 13 ≤ leastMissingPrime n
  · simpa [pointCountBound, goodPrimeGonalityBound] using
      goodPrimeGonalityBound_of_leastMissingPrime_ge_thirteen hn0 h
  have hn' := le_psi hn0
  suffices ∀ p : ℕ, p.Prime → p < 13 →
      24 * (p + 1) * (p ^ 2 + 1) < (1 * psi n) * (p - 1) from
    this _ (leastMissingPrime_spec hn0).1 (lt_of_not_ge h)
  intro p hp hlt
  interval_cases p <;> norm_num at hp <;> norm_num <;> omega

theorem largeLevelExceptions_iff {n : ℕ} (hn : 500 < n) :
    ¬ pointCountBound n 1 ↔ n ∈ largeTraceLevels := by
  rw [← smallPrimeScan, List.mem_filter, List.mem_range'_1, decide_eq_true_eq]
  exact ⟨fun h => ⟨⟨by omega, lt_of_not_ge fun h' => h (pointCountBound_of_ge_3514 h')⟩, h⟩,
    And.right⟩

set_option maxHeartbeats 0 in
private theorem largeIndexCheck :
    largeTraceLevels.all (fun n =>
      decide ((¬ pointCountBound n 2 ↔ n = 630) ∧ pointCountBound n 3)) = true := by
  decide +kernel

/-- Exact failures of the estimate at the least good prime, for every positive index. -/
theorem largeLevelPairs_iff {n i : ℕ} (hn : 500 < n) (hi : 1 ≤ i) :
    ¬ pointCountBound n i ↔ (i = 1 ∧ n ∈ largeTraceLevels) ∨ (i = 2 ∧ n = 630) := by
  by_cases hm : n ∈ largeTraceLevels
  · obtain ⟨htwo, hthree⟩ := of_decide_eq_true (List.all_eq_true.mp largeIndexCheck n hm)
    rcases eq_or_lt_of_le hi with rfl | hi'
    · simp [hm, (largeLevelExceptions_iff hn).mpr hm]
    rcases eq_or_lt_of_le (show 2 ≤ i by omega) with rfl | hgt
    · simp [htwo]
    simp [pointCountBound_mono (show 3 ≤ i by omega) hthree,
      show i ≠ 1 by omega, show i ≠ 2 by omega]
  have h630 : n ≠ 630 := by
    rintro rfl
    exact hm (by decide)
  have h1 : pointCountBound n 1 := by_contra fun h => hm ((largeLevelExceptions_iff hn).mp h)
  simp [hm, h630, pointCountBound_mono hi h1]

theorem strictTraceDelta_of_105 {n : ℕ} (h : 105 ∣ n ∧ ¬11 ∣ n) :
    StrictTraceDelta n 11 := by
  intro _ _ hc Δ
  exact strictTraceDelta_of_X0 (by decide) (strictTraceX0_of (c := 144) (by norm_num)
    (Hecke630.gamma0_T11_sq_gt n h.1 h.2)) hc Δ

theorem largeTrace {n : ℕ} (hm : n ∈ largeTraceLevels) :
    StrictTraceDelta n (leastMissingPrime n) := by
  simp only [largeTraceLevels, List.mem_cons, List.not_mem_nil, or_false] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact strictTraceDelta_of_X0 (ℓ := 7) (by decide) x0_510
  · exact strictTraceDelta_of_X0 (ℓ := 7) (by decide) x0_540
  · exact strictTraceDelta_of_X0 (ℓ := 7) (by decide) x0_570
  · exact strictTraceDelta_of_X0 (ℓ := 7) (by decide) x0_600
  all_goals exact strictTraceDelta_of_105 (by decide)

/-- Every level above 500 passes at least one test at its least good prime. -/
theorem largeLevels {n i : ℕ} (hn : 500 < n) (hi : 1 ≤ i) :
    pointCountBound n i ∨ StrictTraceDelta n (leastMissingPrime n) := by
  by_cases h : pointCountBound n 1
  · exact Or.inl (pointCountBound_mono hi h)
  exact Or.inr (largeTrace ((largeLevelExceptions_iff hn).mp h))

end Paper60.SectionSeven
