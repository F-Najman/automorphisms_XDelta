import SectionEightEisen63A

/-! # Cusp constants for the twelve level-63 combinations in family A -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen.Level63A
open Arithmetic63

theorem atInfinity : ∀ i (a : ZMod 63),
    ∑ t, w i t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0 := by
  decide +kernel

private theorem convolution (r : Fin 7) : ∀ i (k : ZMod 63), k.val / 9 = r.val →
    ∑ t, w i t * conv (poly (e t).1) (poly (e t).2) k = 0 := by
  fin_cases r <;> decide +kernel

theorem atZero (i : Fin 12) (k : ZMod 63) :
    ∑ t, w i t * conv (poly (e t).1) (poly (e t).2) k = 0 :=
  convolution ⟨k.val / 9, by have := k.val_lt; omega⟩ i k rfl

#print axioms atInfinity
#print axioms atZero

end Paper60.OggPort.Scan.Eisen.Level63A
