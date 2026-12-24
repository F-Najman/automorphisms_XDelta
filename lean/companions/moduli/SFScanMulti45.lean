import SectionEightThreeCusp

/-! # Cusp identities at level 45 for second indices of gcd 1 or (5,) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 9) :
    ∀ c : ZMod 45, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(45 / c.val.gcd 45) : ZMod 45) = 0 ∧
      ∀ x : ZMod 45, (∑ y, beta (x+y*c)) =
        (c.val.gcd 45 : ℤ) * beta (x*(↑(45 / c.val.gcd 45) : ZMod 45)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 9) :
    ∀ j : ZMod 45, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 45 = 5) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 45, if r*j = k then UnitRow.offset r - 45 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods45 (c : ZMod 45) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 45), c*k = 0 ∧
      ∀ x : ZMod 45, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers45 (j : ZMod 45)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 45 = 5) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 45, if r*j = k then UnitRow.offset r - 45 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods45
#print axioms sfFibers45

end Paper60.OggPort.Scan.Eisen
