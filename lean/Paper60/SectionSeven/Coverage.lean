import Paper60.SectionSeven.AllIntermediate
import Paper60.SectionSeven.TraceTransfer

/-! # The Section 7 numerical alternative, including the two multiples of 222 -/

namespace Paper60.SectionSeven

open CharacterHeckeWork.ResidualTraceAssembly

theorem strictTraceDelta_444 : StrictTraceDelta 444 5 :=
  strictTraceDelta_of_dvd (by decide : 222 ∣ 444) (by decide) strictTraceDelta_222

/-- All indices and levels above 200. Only the full diamond quotient at
one of the 107 listed levels can still require an additional argument. -/
theorem numericalAbove200 {n i : ℕ} (hn : 200 < n) (hi : 1 ≤ i) :
    pointCountBound n i ∨ HasStrictTrace n ∨ (i = 1 ∧ n ∈ residualX0) :=
  reduction_of_trace222 strictTraceDelta_222 hn hi

end Paper60.SectionSeven
