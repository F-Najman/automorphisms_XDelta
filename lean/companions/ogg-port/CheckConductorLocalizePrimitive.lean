import Mathlib.Basic.Complex.Basic
import Mathlib.NumberTheory.DirichletCharacter.Basic

/-! # Primitivity at a prime power after multiplication by a lower-level character -/

set_option autoImplicit false

namespace Paper60.OggPort.Conductor

open DirichletCharacter

/-- At a prime power, multiplying a primitive character by one lifted from any
proper divisor preserves primitivity. -/
theorem primitive_mul_changeLevel {m s q r : ℕ} [NeZero m]
    (ψ : DirichletCharacter ℂ m) (θ : DirichletCharacter ℂ s)
    (hψ : ψ.IsPrimitive) (hq : q.Prime) (hm : m = q ^ r) (hs : s ∣ m) (hsm : s ≠ m) :
    (ψ * DirichletCharacter.changeLevel hs θ).IsPrimitive := by
  let χ := ψ * DirichletCharacter.changeLevel hs θ
  have h := conductor_mul_dvd_lcm_conductor χ (DirichletCharacter.changeLevel hs θ)⁻¹
  have hcancel : χ * (DirichletCharacter.changeLevel hs θ)⁻¹ = ψ := mul_inv_cancel_right _ _
  rw [hcancel, (isPrimitive_def _).mp hψ, conductor_inv, conductor_changeLevel] at h
  refine (isPrimitive_def χ).mpr (Nat.dvd_antisymm χ.conductor_dvd_level ?_)
  -- The divisors of a prime power are totally ordered by divisibility.
  obtain ⟨i, -, hi⟩ := (Nat.dvd_prime_pow hq).mp (χ.conductor_dvd_level.trans hm.dvd)
  obtain ⟨j, -, hj⟩ := (Nat.dvd_prime_pow hq).mp (hs.trans hm.dvd)
  rcases le_total i j with hij | hji
  · have hc : χ.conductor ∣ s := by rw [hi, hj]; exact pow_dvd_pow _ hij
    exact (hsm (Nat.dvd_antisymm hs (h.trans (Nat.lcm_dvd hc θ.conductor_dvd_level)))).elim
  · have hc : s ∣ χ.conductor := by rw [hi, hj]; exact pow_dvd_pow _ hji
    exact h.trans (Nat.lcm_dvd dvd_rfl (θ.conductor_dvd_level.trans hc))

#print axioms primitive_mul_changeLevel

end Paper60.OggPort.Conductor
