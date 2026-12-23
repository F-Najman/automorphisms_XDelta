import SectionEightMixedCusp
import SectionEightEisenPeriods

/-! # Cusp identities at level 23 for quadratic Eisenstein products with second index of gcd 1 or 2
(s1; same proof as the library's `Eisen.Paired.three26`) -/

set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 14000

namespace Paper60.SFScan
open Paper60.OggPort.Scan.Eisen Paper60.OggPort.Scan.Eisen.Paired Paper60.OggPort.Scan.Eisen.UnitRow

theorem level23 : Level 23 2 1 where
  per := periods_of_gcd (by decide +kernel)
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms level23

end Paper60.SFScan
