import SectionEightEisen81H18

/-! # Level 81 Fourier coefficients from degree 0 through 59 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen.Level81H18
open Level81Orbit

private theorem block0 (r : Fin 4) : ∀ i (n : Fin 109),
    n.val < 60 → n.val / 15 = r.val → jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded0 (i : Fin 10) (n : Fin 109) (hi : n.val < 60) :
    jet e (w i) n = q i n :=
  block0 ⟨n.val / 15, by omega⟩ i n hi rfl

#print axioms expanded0

end Paper60.OggPort.Scan.Eisen.Level81H18
