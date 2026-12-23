import SectionEightMixedCusp

/-! # The common fiber calculation at 57 -/

set_option autoImplicit false
set_option maxHeartbeats 32000000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Eisen.Paired

theorem level57 : Level 57 3 20 where
  per := UnitRow.periods_pending.2.2.2.2.1
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms level57
end Paper60.OggPort.Scan.Eisen.Paired
