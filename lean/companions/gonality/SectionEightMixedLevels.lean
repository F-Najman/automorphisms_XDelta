import SectionEightMixedCusp

/-! # The half-turn and boundary polynomial checks, once per level -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Eisen.Paired
open UnitRow

theorem level33 : Level 33 11 10 where
  per := periods_pending.1
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms level33

theorem level35 : Level 35 5 29 where
  per := periods_pending.2.1
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms level35

theorem level39 : Level 39 13 25 where
  per := periods_pending.2.2.1
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms level39

theorem level45 : Level 45 5 19 where
  per := periods_pending.2.2.2.1
  square := by decide
  odd := by decide +kernel
  fix := by decide +kernel
  fiber := by decide +kernel

#print axioms level45

end Paper60.OggPort.Scan.Eisen.Paired
