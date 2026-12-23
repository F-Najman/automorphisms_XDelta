import SectionEightThreeCusp

/-! # Cusp identities at level 30 for second indices of gcd 1 or (2, 3, 5) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 6) :
    ∀ c : ZMod 30, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(30 / c.val.gcd 30) : ZMod 30) = 0 ∧
      ∀ x : ZMod 30, (∑ y, beta (x+y*c)) =
        (c.val.gcd 30 : ℤ) * beta (x*(↑(30 / c.val.gcd 30) : ZMod 30)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 6) :
    ∀ j : ZMod 30, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 30 = 2 ∨ j.val.gcd 30 = 3 ∨ j.val.gcd 30 = 5) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 30, if r*j = k then UnitRow.offset r - 30 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods30 (c : ZMod 30) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 30), c*k = 0 ∧
      ∀ x : ZMod 30, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers30 (j : ZMod 30)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 30 = 2 ∨ j.val.gcd 30 = 3 ∨ j.val.gcd 30 = 5) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 30, if r*j = k then UnitRow.offset r - 30 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods30
#print axioms sfFibers30

end Paper60.OggPort.Scan.Eisen
