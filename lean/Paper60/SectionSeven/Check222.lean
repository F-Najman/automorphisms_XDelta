import Paper60.SectionSeven.Jets222
import Paper60.SectionSeven.Reduction

/-! # Verification of the three integral Hecke identities at level 222 -/

namespace Paper60.SectionSeven.Trace222

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem candidate_check : JetCheck candidate := by
  unfold JetCheck
  decide +kernel

/-- The outstanding comparison is between sixteen explicit truncated series
and the coefficients of the corresponding formal Euler products. -/
def EulerComparison : Prop :=
  ∀ i n, n ≤ 1900 → etaCoeff i n = candidate i n

theorem strictTraceDelta_of_eulerComparison (h : EulerComparison) :
    CharacterHeckeWork.ResidualTraceAssembly.StrictTraceDelta 222 5 :=
  strictTraceDelta_of_integralCertificate (integral_of_jetCheck candidate_check h)

theorem intermediate_numerical_of_eulerComparison (h : EulerComparison)
    {n i : ℕ} (hn : 200 < n) (hi : 2 ≤ i) :
    pointCountBound n i ∨ HasStrictTrace n := by
  by_cases he : n = 222
  · subst n
    exact Or.inr ⟨5, by decide, by decide, strictTraceDelta_of_eulerComparison h⟩
  exact intermediate_numerical hn hi (Or.inl he)

end Paper60.SectionSeven.Trace222
