import SectionEightEisen81Orbit

/-! # Vanishing of the cusp constants for the ten forms at level 81 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen.Level81H18
open Level81Orbit

private theorem infinity : ∀ i (a : ZMod 81),
    ∑ t, w i t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0 := by
  decide +kernel

/-- Split the cyclic convolution into nine blocks to bound memory use. -/
private theorem convolution (r : Fin 9) : ∀ i (k : ZMod 81), k.val / 9 = r.val →
    ∑ t, w i t * UnitRow.conv (UnitRow.poly (e t).1) (UnitRow.poly (e t).2) k = 0 := by
  fin_cases r <;> decide +kernel

theorem boundary (i : Fin 10) : UnitRow.Boundary e (w i) where
  units := by decide +kernel
  atInfinity := infinity i
  atZero k := convolution ⟨k.val / 9, by have := k.val_lt; omega⟩ i k rfl

#print axioms boundary

end Paper60.OggPort.Scan.Eisen.Level81H18
