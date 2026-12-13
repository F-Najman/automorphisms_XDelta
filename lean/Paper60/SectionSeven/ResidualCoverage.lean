import Paper60.SectionSeven.ResidualTrace
import Paper60.SectionSeven.Coverage

/-! # The remaining full-diamond levels after the additional trace certificates -/

namespace Paper60.SectionSeven

def openX0 : List ℕ := residualX0.filter fun n ↦ decide (n ∉ residualTraceLevels)

set_option maxHeartbeats 0 in
theorem openX0_spec : openX0.Nodup ∧ openX0.length = 65 ∧ openX0.max? = some 438 ∧
    (openX0.all fun n ↦ decide (200 < n ∧ n ≤ 438)) = true := by
  decide +kernel

/-- Only the 65 full diamond quotients in `openX0` still need a separate argument. -/
theorem numericalAbove200_refined {n i : ℕ} (hn : 200 < n) (hi : 1 ≤ i) :
    pointCountBound n i ∨ HasStrictTrace n ∨ (i = 1 ∧ n ∈ openX0) := by
  rcases numericalAbove200 hn hi with h | h | ⟨e,hm⟩
  · exact .inl h
  · exact .inr (.inl h)
  by_cases h : n ∈ residualTraceLevels
  · exact .inr (.inl (residualTrace h))
  exact .inr (.inr ⟨e,List.mem_filter.mpr ⟨hm,decide_eq_true h⟩⟩)

end Paper60.SectionSeven
