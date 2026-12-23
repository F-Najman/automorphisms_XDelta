import SectionEightThreeCusp

/-! # Cusp identities at level 80 for second indices of gcd 1 or (2, 5) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 16) :
    ∀ c : ZMod 80, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(80 / c.val.gcd 80) : ZMod 80) = 0 ∧
      ∀ x : ZMod 80, (∑ y, beta (x+y*c)) =
        (c.val.gcd 80 : ℤ) * beta (x*(↑(80 / c.val.gcd 80) : ZMod 80)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 16) :
    ∀ j : ZMod 80, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 80 = 2 ∨ j.val.gcd 80 = 5) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 80, if r*j = k then UnitRow.offset r - 80 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods80 (c : ZMod 80) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 80), c*k = 0 ∧
      ∀ x : ZMod 80, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers80 (j : ZMod 80)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 80 = 2 ∨ j.val.gcd 80 = 5) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 80, if r*j = k then UnitRow.offset r - 80 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods80
#print axioms sfFibers80

end Paper60.OggPort.Scan.Eisen
