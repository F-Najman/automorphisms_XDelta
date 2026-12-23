import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 3 at level 48 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 10) :
    ∀ c : ZMod 48, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(48 / c.val.gcd 48) : ZMod 48) = 0 ∧
      ∀ x : ZMod 48, (∑ y, beta (x+y*c)) =
        (c.val.gcd 48 : ℤ) * beta (x*(↑(48 / c.val.gcd 48) : ZMod 48)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 10) :
    ∀ j : ZMod 48, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 48 = 2 ∨ j.val.gcd 48 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 48, if r*j = k then UnitRow.offset r - 48 else 0 := by
  fin_cases r <;> decide +kernel

theorem fiberLevel48 : FiberLevel 48 3 where
  per := by
    intro c hc
    exact ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩
  fiber := fun j => fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl

#print axioms fiberLevel48

end Paper60.OggPort.Scan.Eisen
