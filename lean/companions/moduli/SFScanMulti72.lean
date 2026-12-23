import SectionEightThreeCusp

/-! # Cusp identities at level 72 for second indices of gcd 1 or (2, 3, 9) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 15) :
    ∀ c : ZMod 72, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(72 / c.val.gcd 72) : ZMod 72) = 0 ∧
      ∀ x : ZMod 72, (∑ y, beta (x+y*c)) =
        (c.val.gcd 72 : ℤ) * beta (x*(↑(72 / c.val.gcd 72) : ZMod 72)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 15) :
    ∀ j : ZMod 72, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 72 = 2 ∨ j.val.gcd 72 = 3 ∨ j.val.gcd 72 = 9) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 72, if r*j = k then UnitRow.offset r - 72 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods72 (c : ZMod 72) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 72), c*k = 0 ∧
      ∀ x : ZMod 72, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers72 (j : ZMod 72)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 72 = 2 ∨ j.val.gcd 72 = 3 ∨ j.val.gcd 72 = 9) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 72, if r*j = k then UnitRow.offset r - 72 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods72
#print axioms sfFibers72

end Paper60.OggPort.Scan.Eisen
