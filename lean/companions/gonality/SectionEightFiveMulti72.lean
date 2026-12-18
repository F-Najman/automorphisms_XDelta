import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 3 or 9 at level 72 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 15) :
    ∀ c : ZMod 72, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(72 / c.val.gcd 72) : ZMod 72) = 0 ∧
      ∀ x : ZMod 72, (∑ y, beta (x+y*c)) =
        (c.val.gcd 72 : ℤ) * beta (x*(↑(72 / c.val.gcd 72) : ZMod 72)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 15) :
    ∀ j : ZMod 72, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 72 = 2 ∨ j.val.gcd 72 = 3 ∨ j.val.gcd 72 = 9) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 72, if r*j = k then UnitRow.offset r - 72 else 0 := by
  fin_cases r <;> decide +kernel

theorem periods72 (c : ZMod 72) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 72), c*k = 0 ∧
      ∀ x : ZMod 72, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem fibers72 (j : ZMod 72)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 72 = 2 ∨ j.val.gcd 72 = 3 ∨ j.val.gcd 72 = 9) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 72, if r*j = k then UnitRow.offset r - 72 else 0 :=
  fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms periods72
#print axioms fibers72

end Paper60.OggPort.Scan.Eisen
