import SectionEightEisen81H18

/-! # Level 81 Fourier coefficients from degree 60 through 83 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen.Level81H18
open Level81Orbit

private theorem block60 (r : Fin 2) : ∀ i (n : Fin 109),
    60 ≤ n.val → n.val < 84 → (n.val - 60) / 12 = r.val → jet e (w i) n = q i n := by
  fin_cases r <;> decide +kernel

theorem expanded60 (i : Fin 10) (n : Fin 109) (lo : 60 ≤ n.val) (hi : n.val < 84) :
    jet e (w i) n = q i n :=
  block60 ⟨(n.val - 60) / 12, by omega⟩ i n lo hi rfl

#print axioms expanded60

end Paper60.OggPort.Scan.Eisen.Level81H18
