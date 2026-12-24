import SectionEightThreeCusp

/-! # Cusp identities at level 44 for second indices of gcd 1 or (2, 4) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 9) :
    ∀ c : ZMod 44, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(44 / c.val.gcd 44) : ZMod 44) = 0 ∧
      ∀ x : ZMod 44, (∑ y, beta (x+y*c)) =
        (c.val.gcd 44 : ℤ) * beta (x*(↑(44 / c.val.gcd 44) : ZMod 44)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 9) :
    ∀ j : ZMod 44, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 44 = 2 ∨ j.val.gcd 44 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 44, if r*j = k then UnitRow.offset r - 44 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods44 (c : ZMod 44) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 44), c*k = 0 ∧
      ∀ x : ZMod 44, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers44 (j : ZMod 44)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 44 = 2 ∨ j.val.gcd 44 = 4) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 44, if r*j = k then UnitRow.offset r - 44 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods44
#print axioms sfFibers44

end Paper60.OggPort.Scan.Eisen
