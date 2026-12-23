import SectionEightMixedCusp

/-! # Cusp identities at level 38 for products with second index of gcd 1 or 2 -/

set_option autoImplicit false
set_option maxHeartbeats 96000000
set_option maxRecDepth 14000

namespace Paper60.OggPort.Scan.Eisen.Paired
open UnitRow

theorem three38 : Level 38 2 1 where
  per := periods_of_gcd (by decide +kernel)
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms three38

end Paper60.OggPort.Scan.Eisen.Paired
