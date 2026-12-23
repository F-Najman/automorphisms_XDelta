import CheckScanPowerEta

/-! # The inert prime 7 at levels 256 and 512

Four eta-quotient combinations at level 128 have eigenvalues 4, 4,
−4, −4. Their two degeneracy images at level 256 give eight independent
eigenvectors and contribute 128 to the trace of the square. -/

set_option autoImplicit false

namespace Paper60.OggPort.Scan

open SectionSeven CharacterHeckeWork.ResidualTraceAssembly

theorem strictTraceX0_256_7 : StrictTraceX0 256 7 := by
  intro _ _
  exact lt_of_lt_of_le (by norm_num) Residual.Source128T7.lowerBound256

theorem strictTraceDelta_256_7 : StrictTraceDelta 256 7 :=
  strictTraceDelta_of_X0 (by decide) strictTraceX0_256_7

theorem strictTraceDelta_512_7 : StrictTraceDelta 512 7 :=
  strictTraceDelta_of_dvd (by decide : 256 ∣ 512) (by decide) strictTraceDelta_256_7

#print axioms Residual.Source128T7.lowerBound256
#print axioms strictTraceX0_256_7
#print axioms strictTraceDelta_256_7
#print axioms strictTraceDelta_512_7

end Paper60.OggPort.Scan
