import Paper60.SectionSeven.LargeLevels
import Paper60.SectionSeven.MediumTrace
import Paper60.SectionSeven.Trace204
import Paper60.SectionSeven.ExtraTrace

/-!
# Reduction of the numerical tests in Section 7

We allow the prime used for the trace to differ from the least good prime.
The list below records only what is left by these certificates. Membership
does not assert that the trace inequality fails.
-/

namespace Paper60.SectionSeven

open Levels CharacterHeckeWork.ResidualTraceAssembly

def HasStrictTrace (n : ℕ) : Prop :=
  ∃ p, p.Prime ∧ ¬ p ∣ n ∧ StrictTraceDelta n p

/-- Only the least-prime point-count test and certified traces are used. -/
def mediumTraceLevels : List ℕ := [204, 216, 240, 270, 300] ++ extraTraceLevels

theorem mediumTrace {n : ℕ} (hm : n ∈ mediumTraceLevels) : HasStrictTrace n := by
  simp only [mediumTraceLevels, List.mem_append, List.mem_cons, List.not_mem_nil,
    or_false] at hm
  rcases hm with (rfl | rfl | rfl | rfl | rfl) | he
  · exact ⟨7, by decide, by decide, Trace204.strictTraceDelta_204⟩
  · exact MediumTrace.strictTrace_216
  · exact MediumTrace.strictTrace_240
  · exact MediumTrace.strictTrace_270
  · exact MediumTrace.strictTrace_300
  · exact extraTrace he

/-- Provisional index-one levels before the level-222 certificate.
See `residualX0` in TraceTransfer for the final list. -/
def remainingX0 : List ℕ :=
  smallLevelExceptionsIndexOne.filter fun n => decide (n ∉ mediumTraceLevels)

set_option maxHeartbeats 0 in
theorem remainingX0_spec :
    remainingX0.Nodup ∧ remainingX0.length = 109 ∧
    (remainingX0.all fun n => decide (200 < n ∧ n ≤ 500)) = true := by
  decide +kernel

/-- No outstanding index above two, and only level 222 at index two. -/
theorem numerical_reduction {n i : ℕ} (hn : 200 < n) (hi : 1 ≤ i) :
    pointCountBound n i ∨ HasStrictTrace n ∨
      (i = 1 ∧ n ∈ remainingX0) ∨ (i = 2 ∧ n = 222) := by
  by_cases hhi : n ≤ 500
  · rcases smallLevels_reduction hn hhi hi with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨11, by decide, h.2, strictTraceDelta_of_105 h⟩)
    by_cases hm : n ∈ mediumTraceLevels
    · exact Or.inr (Or.inl (mediumTrace hm))
    right
    right
    simp only [smallLevelExceptions, List.mem_append, List.mem_map, Prod.mk.injEq] at h
    rcases h with ⟨m, hm', rfl, rfl⟩ | ⟨m, hm', rfl, rfl⟩
    · exact Or.inl ⟨rfl, List.mem_filter.mpr ⟨hm', decide_eq_true hm⟩⟩
    · right
      refine ⟨rfl, ?_⟩
      simp only [smallLevelExceptionsIndexTwo, List.mem_cons, List.not_mem_nil, or_false] at hm'
      rcases hm' with rfl | rfl | rfl | rfl | rfl | rfl
      all_goals first | rfl | exact absurd (by decide) hm
  · obtain ⟨hp, hg⟩ := leastMissingPrime_spec (show n ≠ 0 by omega)
    exact (largeLevels (lt_of_not_ge hhi) hi).imp_right fun h => Or.inl ⟨_, hp, hg, h⟩

theorem intermediate_numerical {n i : ℕ} (hn : 200 < n) (hi : 2 ≤ i)
    (hex : n ≠ 222 ∨ 3 ≤ i) : pointCountBound n i ∨ HasStrictTrace n := by
  rcases numerical_reduction hn (show 1 ≤ i by omega) with h | h | h | h
  · exact Or.inl h
  · exact Or.inr h
  · omega
  · omega

end Paper60.SectionSeven
