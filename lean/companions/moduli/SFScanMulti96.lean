import SectionEightThreeCusp

/-! # Cusp identities at level 96 for second indices of gcd 1 or (2, 3) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 20) :
    ∀ c : ZMod 96, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(96 / c.val.gcd 96) : ZMod 96) = 0 ∧
      ∀ x : ZMod 96, (∑ y, beta (x+y*c)) =
        (c.val.gcd 96 : ℤ) * beta (x*(↑(96 / c.val.gcd 96) : ZMod 96)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 20) :
    ∀ j : ZMod 96, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 96 = 2 ∨ j.val.gcd 96 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 96, if r*j = k then UnitRow.offset r - 96 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods96 (c : ZMod 96) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 96), c*k = 0 ∧
      ∀ x : ZMod 96, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers96 (j : ZMod 96)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 96 = 2 ∨ j.val.gcd 96 = 3) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 96, if r*j = k then UnitRow.offset r - 96 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods96
#print axioms sfFibers96

end Paper60.OggPort.Scan.Eisen
