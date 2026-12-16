import TauCeti.NumberTheory.DirichletCharacter.LocalFactor
import TauCeti.NumberTheory.DirichletCharacter.PrimeToPart
import TauCeti.NumberTheory.ModularForms.Newforms.Twist

/-! # Lemma 3.1(b) reduced to primitive characters at a prime power

At each prime we first twist by the prime-to-`q` part of the character.
The general upper bound for twist levels prevents this step from increasing
the `q`-part of the level. The second twist uses only the primitive local
factor at `q`.
-/

set_option autoImplicit false

namespace Paper60.OggPort.Conductor

open HeckeRing.GL2 DirichletCharacter TauCeti

/-- The lower bound needed at a prime where the twisting conductor has
larger valuation than the source level. -/
def PrimePowerBound : Prop :=
  ∀ {N m q r : ℕ} [NeZero N] [NeZero m] (F : Newform N 2) (ψ : DirichletCharacter ℂ m),
    ψ.IsPrimitive → q.Prime → 0 < r → m = q ^ r → ¬ m ∣ N → m ∣ F.primitiveTwistLevel ψ

variable {N m B : ℕ}

/-- The two CRT restrictions recover the primitive character at its conductor. -/
theorem primeToPart_mul_localFactor (ψ : DirichletCharacter ℂ m) (q : ℕ) :
    (primeToPart q ψ).changeLevel (Nat.ordCompl_dvd ψ.conductor q) *
      (localFactor q ψ.primitiveCharacter).changeLevel (Nat.ordProj_dvd ψ.conductor q) =
      ψ.primitiveCharacter := by
  let h := TauCeti.Nat.isExactDivisor_primePow (N := ψ.conductor) (p := q)
  rw [mul_comm, eq_comm]
  apply MulChar.ext
  intro u
  have hu := congrArg Units.val (DFunLike.congr_fun
    (h.eq_mul_comp_unitsMap ψ.primitiveCharacter.toUnitHom) u)
  simpa [localFactor, changeLevel_def, primeToPart] using hu

variable [NeZero N] [NeZero m]

/-- A twist away from a prime cannot increase its exponent in the newform level. -/
theorem dvd_of_dvd_twistLevel_of_coprime (F : Newform N 2) (ξ : DirichletCharacter ℂ m)
    {d : ℕ} (hc : d.Coprime m) (hd : d ∣ F.primitiveTwistLevel ξ) : d ∣ N := by
  have h : F.primitiveTwistLevel ξ ∣ N * (m * m) :=
    F.primitiveTwistLevel_dvd ξ (by rw [← mul_assoc]; exact dvd_mul_right _ _)
      (dvd_mul_left _ _)
  exact (hc.mul_right hc).dvd_of_dvd_mul_right (hd.trans h)

/-- Lemma 3.1(b) for arbitrary moduli, given the prime-power lower bound.
The ambient level need only be a common multiple of the two newform levels. -/
theorem conductor_dvd_of_primePowerBound (h : PrimePowerBound)
    (F : Newform N 2) (ψ : DirichletCharacter ℂ m)
    (hN : N ∣ B) (hT : F.primitiveTwistLevel ψ ∣ B) : ψ.conductor ∣ B := by
  have : NeZero ψ.conductor := ⟨ψ.conductor_ne_zero⟩
  apply (Nat.dvd_iff_prime_pow_dvd_dvd B ψ.conductor).mpr
  intro q k hq hk
  apply ((hq.pow_dvd_iff_dvd_ordProj ψ.conductor_ne_zero).mp hk).trans
  by_cases hd : ordProj[q] ψ.conductor ∣ N
  · exact hd.trans hN
  have hr : 0 < ψ.conductor.factorization q := by
    refine Nat.pos_of_ne_zero fun he ↦ hd ?_
    rw [he, pow_zero]
    exact one_dvd _
  have : NeZero (ordCompl[q] ψ.conductor) :=
    ⟨(Nat.ordCompl_pos q ψ.conductor_ne_zero).ne'⟩
  have : NeZero (ordProj[q] ψ.conductor) := ⟨(Nat.ordProj_pos _ _).ne'⟩
  have ht := h (F.primitiveTwist (primeToPart q ψ)) (localFactor q ψ.primitiveCharacter)
    (isPrimitive_localFactor ψ.primitiveCharacter_isPrimitive q) hq hr rfl
    (fun hx ↦ hd (dvd_of_dvd_twistLevel_of_coprime F (primeToPart q ψ)
      ((Nat.coprime_ordCompl hq ψ.conductor_ne_zero).pow_left _) hx))
  rw [Newform.primitiveTwistLevel_primitiveTwist_of_dvd _ _ _
    (Nat.ordCompl_dvd ψ.conductor q) (Nat.ordProj_dvd ψ.conductor q),
    primeToPart_mul_localFactor, ← F.primitiveTwistLevel_changeLevel _ ψ.conductor_dvd_level,
    changeLevel_primitiveCharacter] at ht
  exact ht.trans hT

#print axioms primeToPart_mul_localFactor
#print axioms dvd_of_dvd_twistLevel_of_coprime
#print axioms conductor_dvd_of_primePowerBound

end Paper60.OggPort.Conductor
