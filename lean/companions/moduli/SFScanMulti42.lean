import SectionEightThreeCusp

/-! # Cusp identities at level 42 for second indices of gcd 1 or (2, 3, 7) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 9) :
    ∀ c : ZMod 42, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(42 / c.val.gcd 42) : ZMod 42) = 0 ∧
      ∀ x : ZMod 42, (∑ y, beta (x+y*c)) =
        (c.val.gcd 42 : ℤ) * beta (x*(↑(42 / c.val.gcd 42) : ZMod 42)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 9) :
    ∀ j : ZMod 42, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 42 = 2 ∨ j.val.gcd 42 = 3 ∨ j.val.gcd 42 = 7) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 42, if r*j = k then UnitRow.offset r - 42 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods42 (c : ZMod 42) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 42), c*k = 0 ∧
      ∀ x : ZMod 42, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers42 (j : ZMod 42)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 42 = 2 ∨ j.val.gcd 42 = 3 ∨ j.val.gcd 42 = 7) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 42, if r*j = k then UnitRow.offset r - 42 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods42
#print axioms sfFibers42

end Paper60.OggPort.Scan.Eisen
