import SectionEightThreeCusp

/-! # Cusp identities at level 40 for second indices of gcd 1 or (2, 5) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 8) :
    ∀ c : ZMod 40, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(40 / c.val.gcd 40) : ZMod 40) = 0 ∧
      ∀ x : ZMod 40, (∑ y, beta (x+y*c)) =
        (c.val.gcd 40 : ℤ) * beta (x*(↑(40 / c.val.gcd 40) : ZMod 40)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 8) :
    ∀ j : ZMod 40, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 40 = 2 ∨ j.val.gcd 40 = 5) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 40, if r*j = k then UnitRow.offset r - 40 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods40 (c : ZMod 40) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 40), c*k = 0 ∧
      ∀ x : ZMod 40, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers40 (j : ZMod 40)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 40 = 2 ∨ j.val.gcd 40 = 5) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 40, if r*j = k then UnitRow.offset r - 40 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods40
#print axioms sfFibers40

end Paper60.OggPort.Scan.Eisen
