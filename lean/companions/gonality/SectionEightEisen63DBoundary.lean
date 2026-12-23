import SectionEightEisen63Fiber
import SectionEightEisen63D

/-! # Cusp constants for the 17 level-63 combinations in family D -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
namespace Paper60.OggPort.Scan.Eisen.Level63D
open Arithmetic63

theorem atInfinity : ∀ i (a : ZMod 63),
    ∑ t, w i t * (beta ((e t).1 * a) * beta ((e t).2 * a)) = 0 := by
  decide +kernel

private theorem convolution (r : Fin 16) : ∀ i (k : ZMod 63), k.val / 4 = r.val →
    ∑ t, w i t * conv (poly (e t).1) (Mixed63.coeff (e t).2) k = 0 := by
  fin_cases r <;> decide +kernel

theorem atZero (i : Fin 17) (k : ZMod 63) :
    ∑ t, w i t * conv (poly (e t).1) (Mixed63.coeff (e t).2) k = 0 :=
  convolution ⟨k.val / 4, by have := k.val_lt; omega⟩ i k rfl

#print axioms atInfinity
#print axioms atZero

end Paper60.OggPort.Scan.Eisen.Level63D
