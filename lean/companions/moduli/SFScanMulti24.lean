import SectionEightThreeCusp

/-! # Cusp identities at level 24 for second indices of gcd 1 or (2, 3) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 5) :
    ∀ c : ZMod 24, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(24 / c.val.gcd 24) : ZMod 24) = 0 ∧
      ∀ x : ZMod 24, (∑ y, beta (x+y*c)) =
        (c.val.gcd 24 : ℤ) * beta (x*(↑(24 / c.val.gcd 24) : ZMod 24)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 5) :
    ∀ j : ZMod 24, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 24 = 2 ∨ j.val.gcd 24 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 24, if r*j = k then UnitRow.offset r - 24 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods24 (c : ZMod 24) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 24), c*k = 0 ∧
      ∀ x : ZMod 24, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers24 (j : ZMod 24)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 24 = 2 ∨ j.val.gcd 24 = 3) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 24, if r*j = k then UnitRow.offset r - 24 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods24
#print axioms sfFibers24

end Paper60.OggPort.Scan.Eisen
