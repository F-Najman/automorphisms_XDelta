import Paper60.SectionSeven.Euler222.Form0
import Paper60.SectionSeven.Euler222.Form1
import Paper60.SectionSeven.Euler222.Form2
import Paper60.SectionSeven.Euler222.Form3
import Paper60.SectionSeven.Euler222.Form4
import Paper60.SectionSeven.Euler222.Form5
import Paper60.SectionSeven.Euler222.Form6
import Paper60.SectionSeven.Euler222.Form7
import Paper60.SectionSeven.Euler222.Form8
import Paper60.SectionSeven.Euler222.Form9
import Paper60.SectionSeven.Euler222.Form10
import Paper60.SectionSeven.Euler222.Form11
import Paper60.SectionSeven.Euler222.Form12
import Paper60.SectionSeven.Euler222.Form13
import Paper60.SectionSeven.Euler222.Form14
import Paper60.SectionSeven.Euler222.Form15

/-! # The strict level-222 trace and the numerical tests for proper intermediate groups -/

namespace Paper60.SectionSeven

open CharacterHeckeWork.ResidualTraceAssembly

theorem Trace222.eulerComparison : Trace222.EulerComparison := by
  intro i n hn
  fin_cases i
  · exact Trace222.etaCoeff_0 n hn
  · exact Trace222.etaCoeff_1 n hn
  · exact Trace222.etaCoeff_2 n hn
  · exact Trace222.etaCoeff_3 n hn
  · exact Trace222.etaCoeff_4 n hn
  · exact Trace222.etaCoeff_5 n hn
  · exact Trace222.etaCoeff_6 n hn
  · exact Trace222.etaCoeff_7 n hn
  · exact Trace222.etaCoeff_8 n hn
  · exact Trace222.etaCoeff_9 n hn
  · exact Trace222.etaCoeff_10 n hn
  · exact Trace222.etaCoeff_11 n hn
  · exact Trace222.etaCoeff_12 n hn
  · exact Trace222.etaCoeff_13 n hn
  · exact Trace222.etaCoeff_14 n hn
  · exact Trace222.etaCoeff_15 n hn

theorem strictTraceDelta_222 : StrictTraceDelta 222 5 :=
  Trace222.strictTraceDelta_of_eulerComparison Trace222.eulerComparison

/-- At every level above 200 and every index at least two, either the
point-count bound works at the least good prime or a strict trace works. -/
theorem allIntermediate {n i : ℕ} (hn : 200 < n) (hi : 2 ≤ i) :
    pointCountBound n i ∨ HasStrictTrace n :=
  Trace222.intermediate_numerical_of_eulerComparison Trace222.eulerComparison hn hi

end Paper60.SectionSeven
