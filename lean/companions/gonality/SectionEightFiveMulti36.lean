import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 4 at level 36 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 8) :
    ∀ c : ZMod 36, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(36 / c.val.gcd 36) : ZMod 36) = 0 ∧
      ∀ x : ZMod 36, (∑ y, beta (x+y*c)) =
        (c.val.gcd 36 : ℤ) * beta (x*(↑(36 / c.val.gcd 36) : ZMod 36)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 8) :
    ∀ j : ZMod 36, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 36 = 2 ∨ j.val.gcd 36 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 36, if r*j = k then UnitRow.offset r - 36 else 0 := by
  fin_cases r <;> decide +kernel

theorem fiberLevel36 : FiberLevel 36 4 where
  per := by
    intro c hc
    exact ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩
  fiber := fun j => fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl

#print axioms fiberLevel36

end Paper60.OggPort.Scan.Eisen
