import SectionEightThreeCusp

/-! # Cusp identities at level 36 for second indices of gcd 1 or (2, 4) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 8) :
    ∀ c : ZMod 36, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(36 / c.val.gcd 36) : ZMod 36) = 0 ∧
      ∀ x : ZMod 36, (∑ y, beta (x+y*c)) =
        (c.val.gcd 36 : ℤ) * beta (x*(↑(36 / c.val.gcd 36) : ZMod 36)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 8) :
    ∀ j : ZMod 36, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 36 = 2 ∨ j.val.gcd 36 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 36, if r*j = k then UnitRow.offset r - 36 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods36 (c : ZMod 36) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 36), c*k = 0 ∧
      ∀ x : ZMod 36, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers36 (j : ZMod 36)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 36 = 2 ∨ j.val.gcd 36 = 4) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 36, if r*j = k then UnitRow.offset r - 36 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods36
#print axioms sfFibers36

end Paper60.OggPort.Scan.Eisen
