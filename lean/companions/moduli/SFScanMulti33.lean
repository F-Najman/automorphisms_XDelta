import SectionEightThreeCusp

/-! # Cusp identities at level 33 for second indices of gcd 1 or (3,) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 7) :
    ∀ c : ZMod 33, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(33 / c.val.gcd 33) : ZMod 33) = 0 ∧
      ∀ x : ZMod 33, (∑ y, beta (x+y*c)) =
        (c.val.gcd 33 : ℤ) * beta (x*(↑(33 / c.val.gcd 33) : ZMod 33)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 7) :
    ∀ j : ZMod 33, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 33 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 33, if r*j = k then UnitRow.offset r - 33 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods33 (c : ZMod 33) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 33), c*k = 0 ∧
      ∀ x : ZMod 33, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers33 (j : ZMod 33)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 33 = 3) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 33, if r*j = k then UnitRow.offset r - 33 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods33
#print axioms sfFibers33

end Paper60.OggPort.Scan.Eisen
