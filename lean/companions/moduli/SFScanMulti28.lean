import SectionEightThreeCusp

/-! # Cusp identities at level 28 for second indices of gcd 1 or (2, 4) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 6) :
    ∀ c : ZMod 28, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(28 / c.val.gcd 28) : ZMod 28) = 0 ∧
      ∀ x : ZMod 28, (∑ y, beta (x+y*c)) =
        (c.val.gcd 28 : ℤ) * beta (x*(↑(28 / c.val.gcd 28) : ZMod 28)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 6) :
    ∀ j : ZMod 28, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 28 = 2 ∨ j.val.gcd 28 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 28, if r*j = k then UnitRow.offset r - 28 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods28 (c : ZMod 28) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 28), c*k = 0 ∧
      ∀ x : ZMod 28, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers28 (j : ZMod 28)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 28 = 2 ∨ j.val.gcd 28 = 4) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 28, if r*j = k then UnitRow.offset r - 28 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods28
#print axioms sfFibers28

end Paper60.OggPort.Scan.Eisen
