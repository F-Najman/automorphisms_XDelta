import Paper60.Level63SexticRemainderBounds
import Paper60.Level63SexticTowerBounds

/-! Complete kernel verification of the sextic substitutions in the degree-six chart. -/

namespace Paper60.Level63.QuotientPencil.Tower

/-- The chart's signed monomial bounds verify every decoding hypothesis. -/
theorem packedRemainderBounds (g i : Fin 2) : PackedRemainderBounds g i := by
  intro j
  obtain ⟨hl, hr⟩ := zFormalDifference_raw_bounds g i j
  exact ⟨remainderBounds_of_rawMonomialBounds hl, remainderBounds_of_rawMonomialBounds hr⟩

/-- Both transformed sextics have the same multiplier for each generator.
All coefficient comparisons are performed in Lean's kernel. -/
theorem difference_zero {K : Type*} [Field K] (a z : K)
    (hz : CanonicalGenerators.rootEquation z) (g i : Fin 2) :
    mapDifference a z g i = 0 :=
  difference_zero_of_packed_bounds a z hz g i (packedRemainderBounds g i)

end Paper60.Level63.QuotientPencil.Tower
