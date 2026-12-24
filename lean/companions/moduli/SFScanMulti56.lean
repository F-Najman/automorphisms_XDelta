import SectionEightThreeCusp

/-! # Cusp identities at level 56 for second indices of gcd 1 or (2, 7) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 12) :
    ∀ c : ZMod 56, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(56 / c.val.gcd 56) : ZMod 56) = 0 ∧
      ∀ x : ZMod 56, (∑ y, beta (x+y*c)) =
        (c.val.gcd 56 : ℤ) * beta (x*(↑(56 / c.val.gcd 56) : ZMod 56)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 12) :
    ∀ j : ZMod 56, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 56 = 2 ∨ j.val.gcd 56 = 7) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 56, if r*j = k then UnitRow.offset r - 56 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods56 (c : ZMod 56) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 56), c*k = 0 ∧
      ∀ x : ZMod 56, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers56 (j : ZMod 56)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 56 = 2 ∨ j.val.gcd 56 = 7) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 56, if r*j = k then UnitRow.offset r - 56 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods56
#print axioms sfFibers56

end Paper60.OggPort.Scan.Eisen
