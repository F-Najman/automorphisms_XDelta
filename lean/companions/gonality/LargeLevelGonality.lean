import AnalyticGonality
import X0Large
import SmallPrime

/-! The strict complex-gonality inequalities in the large-level proof of §7. -/

namespace Paper60.GonalityBridge

open CongruenceSubgroup TauCeti TauCeti.RiemannSurface Levels
open scoped MatrixGroups

/-- At these levels the absolute index at X₀ already suffices for every intermediate group. -/
theorem strict_gammaDelta_of_large_prime {N : ℕ} [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hlarge : 13 ≤ leastMissingPrime N) :
    2 * (leastMissingPrime N + 1) <
      gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N Δ))) := by
  let ell := leastMissingPrime N
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
  let : Fact ell.Prime := ⟨hp⟩
  have hh := goodPrimeGonalityBound_of_leastMissingPrime_ge_thirteen (NeZero.ne N) hlarge
  have hidx : psi N ≤ Δ.index * psi N := Nat.le_mul_of_pos_left _ Δ.index_pos
  exact strict_of_pointCount hp (lt_of_lt_of_le hh (Nat.mul_le_mul_right (ell - 1) hidx))
    (goodPrime_gammaDelta N ell Δ hs hg)

/-- The nontrivial-index ranges in the main proof for N > 200. At index two and
level 630 the two numerical estimates differ, as certified by `level_630_index_two`. -/
theorem largeLevel_gammaDelta {N : ℕ} [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hrange : (500 < N ∧ 2 ≤ Δ.index ∧ (N ≠ 630 ∨ 3 ≤ Δ.index)) ∨
      (200 < N ∧ N ≠ 210 ∧ 4 ≤ Δ.index) ∨ (N = 210 ∧ 7 ≤ Δ.index)) :
    2 * (leastMissingPrime N + 1) <
      gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N Δ))) := by
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
  by_cases h : 13 ≤ leastMissingPrime N
  · exact strict_gammaDelta_of_large_prime Δ hs h
  have h12 : leastMissingPrime N ≠ 12 := by
    intro he
    rw [he] at hp
    exact (by decide : ¬ Nat.Prime 12) hp
  have hsmall : leastMissingPrime N ≤ 11 := by omega
  let : Fact (leastMissingPrime N).Prime := ⟨hp⟩
  apply strict_of_pointCount hp _ (goodPrime_gammaDelta N (leastMissingPrime N) Δ hs hg)
  rcases hrange with ⟨hn, hi, hex⟩ | ⟨hn, he, hi⟩ | ⟨rfl, hi⟩
  · exact pointCount_of_level_gt_500 hn hi hsmall hex
  · exact pointCount_of_level_gt_200 hn he hi hsmall
  · exact pointCount_level_210 hi

/-- The X₀ case in the proof for levels above 500 where the numerical Abramovich
criterion holds, except for its two explicitly certified good-prime exceptions. -/
theorem largeLevel_X0 {N : ℕ} (hN : 500 < N)
    (h : 1600 * (leastMissingPrime N + 1) < 7 * psi N) (h₁ : N ≠ 1050) (h₂ : N ≠ 1260) :
    2 * (leastMissingPrime N + 1) < gonality ℂ (MeromorphicFunction (Analytic.Curve (Gamma0 N))) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
  exact strict_X0_of_goodPrime hp hg (goodPrimeGonalityBound_of_abramovich hN h h₁ h₂)

end Paper60.GonalityBridge
