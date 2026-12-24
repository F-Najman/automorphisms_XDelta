import SectionEightThreeCusp

/-! # Cusp identities at level 39 for second indices of gcd 1 or (3,) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 8) :
    ∀ c : ZMod 39, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(39 / c.val.gcd 39) : ZMod 39) = 0 ∧
      ∀ x : ZMod 39, (∑ y, beta (x+y*c)) =
        (c.val.gcd 39 : ℤ) * beta (x*(↑(39 / c.val.gcd 39) : ZMod 39)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 8) :
    ∀ j : ZMod 39, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 39 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 39, if r*j = k then UnitRow.offset r - 39 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods39 (c : ZMod 39) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 39), c*k = 0 ∧
      ∀ x : ZMod 39, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers39 (j : ZMod 39)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 39 = 3) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 39, if r*j = k then UnitRow.offset r - 39 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods39
#print axioms sfFibers39

end Paper60.OggPort.Scan.Eisen
