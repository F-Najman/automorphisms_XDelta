import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 7 at level 56 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 12) :
    ∀ c : ZMod 56, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(56 / c.val.gcd 56) : ZMod 56) = 0 ∧
      ∀ x : ZMod 56, (∑ y, beta (x+y*c)) =
        (c.val.gcd 56 : ℤ) * beta (x*(↑(56 / c.val.gcd 56) : ZMod 56)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 12) :
    ∀ j : ZMod 56, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 56 = 2 ∨ j.val.gcd 56 = 7) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 56, if r*j = k then UnitRow.offset r - 56 else 0 := by
  fin_cases r <;> decide +kernel

theorem fiberLevel56 : FiberLevel 56 7 where
  per := by
    intro c hc
    exact ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩
  fiber := fun j => fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl

#print axioms fiberLevel56

end Paper60.OggPort.Scan.Eisen
