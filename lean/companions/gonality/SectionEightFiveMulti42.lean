import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 3 or 7 at level 42 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 9) :
    ∀ c : ZMod 42, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(42 / c.val.gcd 42) : ZMod 42) = 0 ∧
      ∀ x : ZMod 42, (∑ y, beta (x+y*c)) =
        (c.val.gcd 42 : ℤ) * beta (x*(↑(42 / c.val.gcd 42) : ZMod 42)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 9) :
    ∀ j : ZMod 42, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 42 = 2 ∨ j.val.gcd 42 = 3 ∨ j.val.gcd 42 = 7) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 42, if r*j = k then UnitRow.offset r - 42 else 0 := by
  fin_cases r <;> decide +kernel

theorem periods42 (c : ZMod 42) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 42), c*k = 0 ∧
      ∀ x : ZMod 42, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem fibers42 (j : ZMod 42)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 42 = 2 ∨ j.val.gcd 42 = 3 ∨ j.val.gcd 42 = 7) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 42, if r*j = k then UnitRow.offset r - 42 else 0 :=
  fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms periods42
#print axioms fibers42

end Paper60.OggPort.Scan.Eisen
