import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 3 at level 96 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 20) :
    ∀ c : ZMod 96, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(96 / c.val.gcd 96) : ZMod 96) = 0 ∧
      ∀ x : ZMod 96, (∑ y, beta (x+y*c)) =
        (c.val.gcd 96 : ℤ) * beta (x*(↑(96 / c.val.gcd 96) : ZMod 96)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 20) :
    ∀ j : ZMod 96, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 96 = 2 ∨ j.val.gcd 96 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 96, if r*j = k then UnitRow.offset r - 96 else 0 := by
  fin_cases r <;> decide +kernel

theorem fiberLevel96 : FiberLevel 96 3 where
  per := by
    intro c hc
    exact ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩
  fiber := fun j => fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl

#print axioms fiberLevel96

end Paper60.OggPort.Scan.Eisen
