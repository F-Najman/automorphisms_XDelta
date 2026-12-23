import CheckRealTwistSupport

/-! # Two opposite inert residue classes avoiding finitely many primes

A positive fundamental discriminant greater than one defines a nontrivial
even quadratic character. Lift a unit on which it is negative to a
modulus also containing the level and the exceptional primes.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.RealTwist

open CongruenceSubgroup ModularFormClass HeckeRing.GL2 ModularCurve TauCeti
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

open TauCeti.Multiquadratic

private theorem exists_negative_unit {d : ℤ} (hd : Int.IsFundamentalDiscr d) (hd₁ : 1 < d) :
    ∃ b : (ZMod d.natAbs)ˣ, fundamentalDiscriminantChar d hd b = -1 := by
  let : NeZero d.natAbs := ⟨by omega⟩
  let χ := fundamentalDiscriminantChar d hd
  by_contra! h
  have he : χ = 1 := by
    apply MulChar.ext
    intro b
    rw [MulChar.one_apply_coe]
    have hsq := DFunLike.congr_fun (fundamentalDiscriminantChar_isQuadratic hd).sq_eq_one
      (b : ZMod d.natAbs)
    rw [MulChar.pow_apply_coe, MulChar.one_apply_coe] at hsq
    exact (sq_eq_one_iff.mp hsq).resolve_right (h b)
  have hc : χ.conductor = d.natAbs := isPrimitive_fundamentalDiscriminantChar hd
  rw [DirichletCharacter.eq_one_iff_conductor_eq_one.mp he] at hc
  omega

variable {N : ℕ} [NeZero N] {d : ℤ} {B : Finset ℕ}

/-- The two classes are chosen uniformly for the entire simultaneous kernel. -/
theorem exists_inert_pair (N : ℕ) [NeZero N] (hd : Int.IsFundamentalDiscr d)
    (hd₁ : 1 < d) (B : Finset ℕ) :
    ∃ (w : ℕ) (_ : NeZero w) (r : (ZMod w)ˣ),
      ∀ f : CuspForm (Gamma1 N) 2, InertKernel d B f → ∀ n : ℕ,
        ((n : ZMod w) = r ∨ (n : ZMod w) = -(r : ZMod w)) → qCoeff f n = 0 := by
  obtain ⟨b, hb⟩ := exists_negative_unit hd hd₁
  let s := (B.sup id).factorial
  let w := N * d.natAbs * s
  have hdpos : 0 < d.natAbs := by omega
  have hs : 0 < s := Nat.factorial_pos _
  let : NeZero w := ⟨(Nat.mul_pos (Nat.mul_pos (NeZero.pos N) hdpos) hs).ne'⟩
  have hdw : d.natAbs ∣ w := dvd_mul_of_dvd_left (dvd_mul_left _ _) _
  have hnw : N ∣ w := dvd_mul_of_dvd_left (dvd_mul_right _ _) _
  obtain ⟨r, hr⟩ := ZMod.unitsMap_surjective hdw b
  refine ⟨w, inferInstance, r, fun f hf n hn => ?_⟩
  have hunit : IsUnit (n : ZMod w) := hn.elim (fun h => h.symm ▸ r.isUnit)
    (fun h => h.symm ▸ r.isUnit.neg)
  have hcop := (ZMod.isUnit_iff_coprime n w).mp hunit
  have hpos : 0 < n := by
    by_contra! hz
    obtain rfl : n = 0 := by omega
    have hw := (hcop.coprime_dvd_right hdw)
    simp at hw
    omega
  apply coeff_zero_of_inertKernel hf n hpos (hcop.coprime_dvd_right hnw)
  · intro q hq hqn hqB
    have hqs : q ∣ s := Nat.dvd_factorial hq.pos (Finset.le_sup (f := id) hqB)
    exact hq.ne_one ((hcop.coprime_dvd_left hqn).eq_one_of_dvd (dvd_mul_of_dvd_right hqs _))
  have hr' : ZMod.castHom hdw (ZMod d.natAbs) (r : ZMod w) = b := congrArg Units.val hr
  rw [← fundamentalDiscriminantChar_intCast hd, Int.cast_natCast,
    ← map_natCast (ZMod.castHom hdw (ZMod d.natAbs)) n]
  rcases hn with h | h
  · rwa [h, hr']
  · rw [h, map_neg, hr', ← neg_one_mul (b : ZMod d.natAbs), map_mul,
      fundamentalDiscriminantChar_neg_one hd, Int.sign_eq_one_of_pos (by omega), one_mul, hb]

#print axioms exists_inert_pair

end

end Paper60.OggPort.RealTwist
