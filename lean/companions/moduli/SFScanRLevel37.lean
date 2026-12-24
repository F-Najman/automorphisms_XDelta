import SectionEightMixedCusp
import SectionEightEisenPeriods

/-! # Cusp identities at level 37 for quadratic Eisenstein products with second index of gcd 1 or 2
(s2, copy of s1's emitlevel.py; same proof as the library's `Eisen.Paired.three26`) -/

set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 14000

namespace Paper60.SFScan
open Paper60.OggPort.Scan.Eisen Paper60.OggPort.Scan.Eisen.Paired Paper60.OggPort.Scan.Eisen.UnitRow

theorem levelR37 : Level 37 2 1 where
  per := periods_of_gcd (by decide +kernel)
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms levelR37

end Paper60.SFScan
