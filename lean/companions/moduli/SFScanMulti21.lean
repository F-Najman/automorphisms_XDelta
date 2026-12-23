import SectionEightThreeCusp

/-! # Cusp identities at level 21 for second indices of gcd 1 or (3,) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 5) :
    ∀ c : ZMod 21, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(21 / c.val.gcd 21) : ZMod 21) = 0 ∧
      ∀ x : ZMod 21, (∑ y, beta (x+y*c)) =
        (c.val.gcd 21 : ℤ) * beta (x*(↑(21 / c.val.gcd 21) : ZMod 21)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 5) :
    ∀ j : ZMod 21, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 21 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 21, if r*j = k then UnitRow.offset r - 21 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods21 (c : ZMod 21) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 21), c*k = 0 ∧
      ∀ x : ZMod 21, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers21 (j : ZMod 21)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 21 = 3) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 21, if r*j = k then UnitRow.offset r - 21 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods21
#print axioms sfFibers21

end Paper60.OggPort.Scan.Eisen
