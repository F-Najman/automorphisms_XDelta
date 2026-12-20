import SectionEightThreeCusp

/-! # Cusp identities for second indices of gcd 1, 2 or 3 or 4 or 5 at level 60 -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem periods (r : Fin 12) :
    ∀ c : ZMod 60, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(60 / c.val.gcd 60) : ZMod 60) = 0 ∧
      ∀ x : ZMod 60, (∑ y, beta (x+y*c)) =
        (c.val.gcd 60 : ℤ) * beta (x*(↑(60 / c.val.gcd 60) : ZMod 60)) := by
  fin_cases r <;> decide +kernel

private theorem fibers (r : Fin 12) :
    ∀ j : ZMod 60, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 60 = 2 ∨ j.val.gcd 60 = 3 ∨ j.val.gcd 60 = 4 ∨ j.val.gcd 60 = 5) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 60, if r*j = k then UnitRow.offset r - 60 else 0 := by
  fin_cases r <;> decide +kernel

theorem periods60 (c : ZMod 60) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 60), c*k = 0 ∧
      ∀ x : ZMod 60, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, periods ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem fibers60 (j : ZMod 60)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 60 = 2 ∨ j.val.gcd 60 = 3 ∨ j.val.gcd 60 = 4 ∨ j.val.gcd 60 = 5) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 60, if r*j = k then UnitRow.offset r - 60 else 0 :=
  fibers ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms periods60
#print axioms fibers60

end Paper60.OggPort.Scan.Eisen
