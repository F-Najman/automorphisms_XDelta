import SectionEightEisen63Mixed

/-! # Boundary polynomials for the level-63 mixed products

For multiplication by an index divisible by 7 the fiber is either empty
or a coset of the seven-element kernel. Evaluate the pushforward by a
single lookup on the image. For 49, lift 7 modulo 9 to the unit 16.
-/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 10000

namespace Paper60.OggPort.Scan.Mixed63
open Eisen.Arithmetic63

def coeff (i k : ZMod 63) : ℤ :=
  if i * i⁻¹ = 1 then poly i k
  else if k * 9 = 0 then poly (if i = 49 then 16 else (i.val / 7 : ℕ)) k
  else 0

private theorem fiberBlock (b : Fin 7) : ∀ i : ZMod 63, i.val / 9 = b.val →
    (i * i⁻¹ = 1 ∨ (i * 9 = 0 ∧ i * 3 ≠ 0)) → ∀ k : ZMod 63,
    coeff i k = ∑ r : ZMod 63, if r*i = k then offset r - 63 else 0 := by
  fin_cases b <;> decide +kernel

theorem fiber (i : ZMod 63) (hi : i * i⁻¹ = 1 ∨ (i * 9 = 0 ∧ i * 3 ≠ 0)) (k : ZMod 63) :
    coeff i k = ∑ r : ZMod 63, if r*i = k then offset r - 63 else 0 :=
  fiberBlock ⟨i.val / 9, by have := i.val_lt; omega⟩ i rfl hi k

theorem seven : ∀ j : ZMod 63, j * 9 = 0 → j * 3 ≠ 0 →
    j * 55 = j ∧ ∃ x : ZMod 63, j * x = 56 := by decide +kernel

theorem odd : ∀ x : ZMod 63, beta (-x) = -beta x := by decide +kernel

#print axioms fiber
#print axioms seven
#print axioms odd

end Paper60.OggPort.Scan.Mixed63
