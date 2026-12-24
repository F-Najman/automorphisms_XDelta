import SectionEightThreeCusp

/-! # Cusp identities at level 100 for second indices of gcd 1 or (2, 4) (s2, generator of s1; same proof
pattern as the library's `SectionEightFiveMulti72`) -/

set_option autoImplicit false
set_option maxHeartbeats 0
set_option maxRecDepth 20000

namespace Paper60.OggPort.Scan.Eisen

private theorem s2PeriodsBlock (r : Fin 20) :
    ∀ c : ZMod 100, c.val / 5 = r.val → c * c⁻¹ ≠ 1 →
      c * (↑(100 / c.val.gcd 100) : ZMod 100) = 0 ∧
      ∀ x : ZMod 100, (∑ y, beta (x+y*c)) =
        (c.val.gcd 100 : ℤ) * beta (x*(↑(100 / c.val.gcd 100) : ZMod 100)) := by
  fin_cases r <;> decide +kernel

private theorem s2FibersBlock (r : Fin 20) :
    ∀ j : ZMod 100, j.val / 5 = r.val →
      (j * j⁻¹ = 1 ∨ j.val.gcd 100 = 2 ∨ j.val.gcd 100 = 4) → ∀ k,
      Three.fiber j k = ∑ r : ZMod 100, if r*j = k then UnitRow.offset r - 100 else 0 := by
  fin_cases r <;> decide +kernel

theorem s2Periods100 (c : ZMod 100) (hc : c * c⁻¹ ≠ 1) :
    ∃ (d : ℤ) (k : ZMod 100), c*k = 0 ∧
      ∀ x : ZMod 100, (∑ y, beta (x+y*c)) = d * beta (x*k) :=
  ⟨_, _, s2PeriodsBlock ⟨c.val / 5, by have := c.val_lt; omega⟩ c rfl hc⟩

theorem s2Fibers100 (j : ZMod 100)
    (hj : j * j⁻¹ = 1 ∨ j.val.gcd 100 = 2 ∨ j.val.gcd 100 = 4) :
    ∀ k, Three.fiber j k = ∑ r : ZMod 100, if r*j = k then UnitRow.offset r - 100 else 0 :=
  s2FibersBlock ⟨j.val / 5, by have := j.val_lt; omega⟩ j rfl hj

#print axioms s2Periods100
#print axioms s2Fibers100

end Paper60.OggPort.Scan.Eisen
