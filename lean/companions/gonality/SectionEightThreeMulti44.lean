import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 11 at level 44 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 9) :
    ∀ c : ZMod 44, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(44 / c.val.gcd 44) : ZMod 44) = 0 ∧
      ∀ x : ZMod 44, (∑ y, beta (x+y*c)) =
        (c.val.gcd 44 : ℤ) * beta (x*(↑(44 / c.val.gcd 44) : ZMod 44)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 9) :
    ∀ j : ZMod 44, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 44 = 2 ∨ j.val.gcd 44 = 11) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 44, if r*j = k then UnitRow.offset r - 44 else 0 := by
  fin_cases r <;> decide +kernel

theorem fiberLevel44 : FiberLevel 44 11 where
  per := by
    intro c hc
    exact ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩
  fiber := fun j => fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl

#print axioms fiberLevel44

end Paper60.OggPort.Scan.Eisen
