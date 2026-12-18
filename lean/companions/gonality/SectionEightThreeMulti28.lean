import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 7 at level 28 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 6) :
    ∀ c : ZMod 28, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(28 / c.val.gcd 28) : ZMod 28) = 0 ∧
      ∀ x : ZMod 28, (∑ y, beta (x+y*c)) =
        (c.val.gcd 28 : ℤ) * beta (x*(↑(28 / c.val.gcd 28) : ZMod 28)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 6) :
    ∀ j : ZMod 28, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 28 = 2 ∨ j.val.gcd 28 = 7) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 28, if r*j = k then UnitRow.offset r - 28 else 0 := by
  fin_cases r <;> decide +kernel

theorem fiberLevel28 : FiberLevel 28 7 where
  per := by
    intro c hc
    exact ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩
  fiber := fun j => fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl

#print axioms fiberLevel28

end Paper60.OggPort.Scan.Eisen
