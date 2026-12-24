import SectionEightThreeCusp

/-! # Cusp identities at level 84 for second indices of gcd 1 or (2, 3, 4, 7) (s2, generator of s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem s2PeriodsBlock (r : Fin 17) :
    ∀ c : ZMod 84, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(84 / c.val.gcd 84) : ZMod 84) = 0 ∧
      ∀ x : ZMod 84, (∑ y, beta (x+y*c)) =
        (c.val.gcd 84 : ℤ) * beta (x*(↑(84 / c.val.gcd 84) : ZMod 84)) := by
  fin_cases r <;> decide +kernel

private theorem s2FibersBlock (r : Fin 17) :
    ∀ j : ZMod 84, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 84 = 2 ∨ j.val.gcd 84 = 3 ∨ j.val.gcd 84 = 4 ∨ j.val.gcd 84 = 7) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 84, if r*j = k then UnitRow.offset r - 84 else 0 := by
  fin_cases r <;> decide +kernel

theorem s2Periods84 (c : ZMod 84) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 84), c*k = 0 ∧
      ∀ x : ZMod 84, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, s2PeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem s2Fibers84 (j : ZMod 84)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 84 = 2 ∨ j.val.gcd 84 = 3 ∨ j.val.gcd 84 = 4 ∨ j.val.gcd 84 = 7) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 84, if r*j = k then UnitRow.offset r - 84 else 0 :=
  s2FibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms s2Periods84
#print axioms s2Fibers84

end Paper60.OggPort.Scan.Eisen
