import TauCeti.NumberTheory.ModularForms.Newforms.Twist
import Paper60.CharacterHeckeWork.CM510.Result

/-! # Stage CM570: `HasCMBy` is a genuine self-twist (reusable, any level)

For a newform `g` of trivial nebentypus with `HasCMBy g D` (`-D` fundamental), the newform attached
to `g ⊗ ε_D` (Tau Ceti's `primitiveTwist`, `ε_D = (-D/·)` the Kronecker character) is `g` itself, at
the same level (`selfTwist_of_hasCMBy`).  This is unconditional.

Consequently the CM-specific named input `CM510.CMRamifiedSquare` (route A of CM510) follows from a
purely local statement about twist levels that does not mention CM at all,
`TwistLevelRamified` (`ramifiedSquare_of_twistLevel`): twisting a trivial-nebentypus newform by
`ε_D` at a prime `p ∣ D` with `p² ∤ M` changes the level.  (Mathematically: `v_p` of the twisted
level is `≥ 2`; Atkin–Li 1978 Thm. 3.1 / Shimura Prop. 3.64 for `p ∤ M`, and the twist of an
unramified twist of Steinberg by a ramified character for `p ∥ M`.)  `TwistLevelRamified` is **not**
proved: Tau Ceti's `Newforms/Twist.lean` gives only the upper bound `primitiveTwistLevel_dvd`. -/

namespace Paper60.CharacterHeckeWork.CM570

open CongruenceSubgroup TauCeti HeckeRing.GL2 UpperHalfPlane
open Paper60.CMBridgeWork

noncomputable section

instance natAbs_neg_neZero (D : ℕ) [NeZero D] : NeZero (-(D : ℤ)).natAbs :=
  ⟨by simpa using NeZero.ne D⟩

theorem neZero_of_fundamental {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) : NeZero D :=
  ⟨fun h ↦ hD.ne_zero (by simp [h])⟩

/-- The quadratic Kronecker character `ε_D = (-D/·)` modulo `|−D|`. -/
abbrev cmChar {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) :
    DirichletCharacter ℂ (-(D : ℤ)).natAbs :=
  kroneckerChar ℂ (-(D : ℤ)) hD.emod_four_eq_zero_or_one hD.ne_zero

theorem cmChar_unit_ne_zero {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (u : (ZMod (-(D : ℤ)).natAbs)ˣ) : cmChar hD (u : ZMod _) ≠ 0 :=
  (u.isUnit.map (cmChar hD)).ne_zero

theorem cmChar_natCast {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (n : ℕ) :
    cmChar hD (n : ZMod (-(D : ℤ)).natAbs) = ((kroneckerSym (-(D : ℤ)) n : ℤ) : ℂ) :=
  kroneckerChar_natCast _ _ n

theorem cmChar_unit_sq {D : ℕ} (hD : Int.IsFundamentalDiscr (-(D : ℤ)))
    (u : (ZMod (-(D : ℤ)).natAbs)ˣ) : cmChar hD (u : ZMod _) ^ 2 = 1 := by
  rcases kroneckerChar_isQuadratic (R := ℂ) hD.emod_four_eq_zero_or_one hD.ne_zero (u : ZMod _)
    with h | h | h
  · exact absurd h (cmChar_unit_ne_zero hD u)
  · rw [h, one_pow]
  · rw [h]; norm_num

/-- **`HasCMBy` is a self-twist (unconditional, any level).**  A newform `g` of level `M`, trivial
nebentypus and CM by `ℚ(√-D)` is its own primitive twist by `ε_D`, at the same level. -/
theorem selfTwist_of_hasCMBy {M : ℕ} [NeZero M] (g : Newform M 2) {D : ℕ} [NeZero D]
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hχ : g.χ = 1) (hcm : DimensionBridge.HasCMBy g D) :
    M = g.primitiveTwistLevel (cmChar hD) ∧
      ⇑g.toCuspForm = ⇑(g.primitiveTwist (cmChar hD)).toCuspForm := by
  have : NeZero (M *(-(D : ℤ)).natAbs) := ⟨mul_ne_zero (NeZero.ne _) (NeZero.ne _)⟩
  refine g.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist (cmChar hD) g
    (L := M * (-(D : ℤ)).natAbs) (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_left _ _)
    ?_ (S := ∅) ?_
  · rw [hχ]
    ext u
    simp only [MonoidHom.one_comp, MonoidHom.mul_apply, MonoidHom.one_apply, one_mul,
      Units.val_one, MonoidHom.pow_apply, MonoidHom.comp_apply,
      Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom]
    exact (cmChar_unit_sq hD _).symm
  · intro p hp hpL _
    have hpM : p.Coprime M := (Nat.coprime_mul_iff_right.mp hpL).1
    have hpD : p.Coprime (-(D : ℤ)).natAbs := (Nat.coprime_mul_iff_right.mp hpL).2
    have hndvd : ¬ p ∣ M := (Nat.Prime.coprime_iff_not_dvd hp).mp hpM
    have hunit : cmChar hD (p : ZMod _) ≠ 0 := by
      have := cmChar_unit_ne_zero hD (ZMod.unitOfCoprime p hpD)
      simpa using this
    rcases kroneckerChar_isQuadratic (R := ℂ) hD.emod_four_eq_zero_or_one hD.ne_zero (p : ZMod _)
      with h | h | h
    · exact absurd h hunit
    · rw [h, one_mul]
    · have hk : kroneckerSym (-(D : ℤ)) p = -1 := by
        have h' : ((kroneckerSym (-(D : ℤ)) p : ℤ) : ℂ) = -1 := (cmChar_natCast hD p).symm.trans h
        exact_mod_cast h'
      rw [hcm p hp hndvd hk, mul_zero]

/-- **Named local input (NOT proved): the level of a twist at a ramified prime.**  Twisting a
weight-two newform of trivial nebentypus by `ε_D` (`-D` fundamental) at a prime `p ∣ D` with
`p² ∤ M` changes the level (in fact `v_p` of the new level is `≥ 2`).  No CM hypothesis. -/
def TwistLevelRamified : Prop :=
  ∀ (M : ℕ) [NeZero M] (g : Newform M 2) (D : ℕ) [NeZero D]
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))), g.χ = 1 →
      ∀ p : ℕ, p.Prime → p ∣ D → ¬ p ^ 2 ∣ M → g.primitiveTwistLevel (cmChar hD) ≠ M

/-- **The CM-specific input of route A reduces to the twist-level input.** -/
theorem ramifiedSquare_of_twistLevel (hT : TwistLevelRamified) : CM510.CMRamifiedSquare := by
  intro M _ g D hD hχ hcm p hp hpD
  have := neZero_of_fundamental hD
  by_contra hsq
  exact hT M g D hD hχ p hp hpD hsq (selfTwist_of_hasCMBy g hD hχ hcm).1.symm

/-- **Converse (unconditional)**: for trivial nebentypus, `HasCMBy g D` is equivalent to the
self-twist identity plus vanishing at the (finitely many) inert-type primes dividing `D`; i.e. the
elementary q-expansion notion and Tau Ceti's twist notion agree at good primes. -/
theorem hasCMBy_iff_selfTwist {M : ℕ} [NeZero M] (g : Newform M 2) {D : ℕ} [NeZero D]
    (hD : Int.IsFundamentalDiscr (-(D : ℤ))) (hχ : g.χ = 1) :
    DimensionBridge.HasCMBy g D ↔
      (∀ p : ℕ, p.Prime → p ∣ D → ¬ p ∣ M → kroneckerSym (-(D : ℤ)) p = -1 →
          (qExpansion 1 g.toCuspForm).coeff p = 0) ∧
        ⇑(g.primitiveTwist (cmChar hD)).toCuspForm = ⇑g.toCuspForm := by
  constructor
  · intro hcm
    exact ⟨fun p hp _ hpM hk ↦ hcm p hp hpM hk, (selfTwist_of_hasCMBy g hD hχ hcm).2.symm⟩
  · rintro ⟨hram, htw⟩ p hp hpM hk
    by_cases hpD : p ∣ D
    · exact hram p hp hpD hpM hk
    · have hpD' : p.Coprime (-(D : ℤ)).natAbs := by
        rw [Int.natAbs_neg, Int.natAbs_natCast]
        exact (Nat.Prime.coprime_iff_not_dvd hp).mpr hpD
      refine g.qExpansion_coeff_eq_zero_of_coe_primitiveTwist_eq (cmChar hD) htw hp
        ((Nat.Prime.coprime_iff_not_dvd hp).mpr hpM) hpD' ?_
      rw [cmChar_natCast, hk]
      norm_num

end

end Paper60.CharacterHeckeWork.CM570
