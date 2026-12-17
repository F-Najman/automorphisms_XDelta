import SectionEightEisenUnit

namespace Paper60.OggPort.Scan.Eisen.UnitRow
set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 9000

theorem periods_of_gcd {N : ℕ} [NeZero N]
    (h : ∀ c x : ZMod N, c * c⁻¹ ≠ 1 →
      (∑ y, beta (x+y*c)) = (c.val.gcd N : ℤ) * beta (x*(↑(N / c.val.gcd N) : ZMod N))) :
    Periods N := by
  intro c hc
  exact ⟨c.val.gcd N, ↑(N / c.val.gcd N), fun x => h c x (fun he => hc (IsUnit.of_mul_eq_one _ he))⟩

theorem periods25 : Periods 25 := periods_of_gcd (by decide +kernel)
theorem periods27 : Periods 27 := periods_of_gcd (by decide +kernel)
/-- The arithmetic input for the remaining composite levels at 2. -/
theorem periods_pending :
    Periods 33 ∧ Periods 35 ∧ Periods 39 ∧ Periods 45 ∧ Periods 57 ∧ Periods 63 ∧ Periods 81 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> exact periods_of_gcd (by decide +kernel)

#print axioms periods_pending
#print axioms periods25
#print axioms periods27
end Paper60.OggPort.Scan.Eisen.UnitRow
