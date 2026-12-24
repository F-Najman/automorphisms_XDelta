import SectionEightThreeCusp

/-! # Cusp identities at level 63 for second indices of gcd 1 or (7,) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 13) :
    ∀ c : ZMod 63, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(63 / c.val.gcd 63) : ZMod 63) = 0 ∧
      ∀ x : ZMod 63, (∑ y, beta (x+y*c)) =
        (c.val.gcd 63 : ℤ) * beta (x*(↑(63 / c.val.gcd 63) : ZMod 63)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 13) :
    ∀ j : ZMod 63, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 63 = 7) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 63, if r*j = k then UnitRow.offset r - 63 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods63 (c : ZMod 63) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 63), c*k = 0 ∧
      ∀ x : ZMod 63, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers63 (j : ZMod 63)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 63 = 7) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 63, if r*j = k then UnitRow.offset r - 63 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods63
#print axioms sfFibers63

end Paper60.OggPort.Scan.Eisen
