import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 4 at level 100 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 20) :
    ∀ c : ZMod 100, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(100 / c.val.gcd 100) : ZMod 100) = 0 ∧
      ∀ x : ZMod 100, (∑ y, beta (x+y*c)) =
        (c.val.gcd 100 : ℤ) * beta (x*(↑(100 / c.val.gcd 100) : ZMod 100)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 20) :
    ∀ j : ZMod 100, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 100 = 2 ∨ j.val.gcd 100 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 100, if r*j = k then UnitRow.offset r - 100 else 0 := by
  fin_cases r <;> decide +kernel

theorem fiberLevel100 : FiberLevel 100 4 where
  per := by
    intro c hc
    exact ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩
  fiber := fun j => fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl

#print axioms fiberLevel100

end Paper60.OggPort.Scan.Eisen
