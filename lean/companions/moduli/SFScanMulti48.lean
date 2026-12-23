import SectionEightThreeCusp

/-! # Cusp identities at level 48 for second indices of gcd 1 or (2, 3) (s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem sfPeriodsBlock (r : Fin 10) :
    ∀ c : ZMod 48, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(48 / c.val.gcd 48) : ZMod 48) = 0 ∧
      ∀ x : ZMod 48, (∑ y, beta (x+y*c)) =
        (c.val.gcd 48 : ℤ) * beta (x*(↑(48 / c.val.gcd 48) : ZMod 48)) := by
  fin_cases r <;> decide +kernel

private theorem sfFibersBlock (r : Fin 10) :
    ∀ j : ZMod 48, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 48 = 2 ∨ j.val.gcd 48 = 3) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 48, if r*j = k then UnitRow.offset r - 48 else 0 := by
  fin_cases r <;> decide +kernel

theorem sfPeriods48 (c : ZMod 48) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 48), c*k = 0 ∧
      ∀ x : ZMod 48, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, sfPeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem sfFibers48 (j : ZMod 48)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 48 = 2 ∨ j.val.gcd 48 = 3) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 48, if r*j = k then UnitRow.offset r - 48 else 0 :=
  sfFibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms sfPeriods48
#print axioms sfFibers48

end Paper60.OggPort.Scan.Eisen
