import SectionEightThreeCusp

/-! # Cusp identities at level 108 for second indices of gcd 1 or (2, 4) (s2, generator of s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem s2PeriodsBlock (r : Fin 22) :
    ∀ c : ZMod 108, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(108 / c.val.gcd 108) : ZMod 108) = 0 ∧
      ∀ x : ZMod 108, (∑ y, beta (x+y*c)) =
        (c.val.gcd 108 : ℤ) * beta (x*(↑(108 / c.val.gcd 108) : ZMod 108)) := by
  fin_cases r <;> decide +kernel

private theorem s2FibersBlock (r : Fin 22) :
    ∀ j : ZMod 108, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 108 = 2 ∨ j.val.gcd 108 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 108, if r*j = k then UnitRow.offset r - 108 else 0 := by
  fin_cases r <;> decide +kernel

theorem s2Periods108 (c : ZMod 108) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 108), c*k = 0 ∧
      ∀ x : ZMod 108, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, s2PeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem s2Fibers108 (j : ZMod 108)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 108 = 2 ∨ j.val.gcd 108 = 4) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 108, if r*j = k then UnitRow.offset r - 108 else 0 :=
  s2FibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms s2Periods108
#print axioms s2Fibers108

end Paper60.OggPort.Scan.Eisen
