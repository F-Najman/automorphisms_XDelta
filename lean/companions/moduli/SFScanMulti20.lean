import SectionEightThreeCusp

/-! # Cusp identities at level 20 for second indices of gcd 1 or (2, 4) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 4) :
    ∀ c : ZMod 20, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(20 / c.val.gcd 20) : ZMod 20) = 0 ∧
      ∀ x : ZMod 20, (∑ y, beta (x+y*c)) =
        (c.val.gcd 20 : ℤ) * beta (x*(↑(20 / c.val.gcd 20) : ZMod 20)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 4) :
    ∀ j : ZMod 20, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 20 = 2 ∨ j.val.gcd 20 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 20, if r*j = k then UnitRow.offset r - 20 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods20 (c : ZMod 20) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 20), c*k = 0 ∧
      ∀ x : ZMod 20, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers20 (j : ZMod 20)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 20 = 2 ∨ j.val.gcd 20 = 4) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 20, if r*j = k then UnitRow.offset r - 20 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods20
#print axioms sfFibers20

end Paper60.OggPort.Scan.Eisen
