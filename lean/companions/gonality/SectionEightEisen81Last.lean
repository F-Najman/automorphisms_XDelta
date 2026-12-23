import SectionEightEisen81H18

/-! # Level 81 Fourier coefficients from degree 84 through 108 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen.Level81H18
open Level81Orbit

private theorem block84 (r : Fin 3) : ∀ i (n : Fin 109),
    84 ≤ n.val → (n.val - 84) / 9 = r.val → jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded84 (i : Fin 10) (n : Fin 109) (lo : 84 ≤ n.val) :
    jet e (w i) n = q i n :=
  block84 ⟨(n.val - 84) / 9, by omega⟩ i n lo rfl

#print axioms expanded84

end Paper60.OggPort.Scan.Eisen.Level81H18
