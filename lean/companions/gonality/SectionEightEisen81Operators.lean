import SectionEightEisen81H18

/-! # Level 81 Hecke and inverse diamond matrix checks through the Sturm bound -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen.Level81H18
open Level81Orbit

theorem heckeChecked : ∀ (i : Fin 10) (n : Fin 55),
    q i (2 * n.val) + (if 2 ∣ n.val then 2 * jet (dilate e 41) (w i) (n.val / 2) else 0) =
      ∑ j, A j i * q j n := by decide +kernel

private theorem diamondBlock (r : Fin 3) : ∀ (i : Fin 10) (n : Fin 55), n.val / 19 = r.val →
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n := by
  fin_cases r <;> decide +kernel

theorem diamondChecked (i : Fin 10) (n : Fin 55) :
    jet (dilate e 2) (w i) n = ∑ j, D j i * q j n :=
  diamondBlock ⟨n.val / 19, by omega⟩ i n rfl

#print axioms heckeChecked
#print axioms diamondChecked

end Paper60.OggPort.Scan.Eisen.Level81H18
