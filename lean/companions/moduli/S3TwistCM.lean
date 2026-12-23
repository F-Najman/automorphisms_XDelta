import S3TwistBlocks

/-! Lemma 3.1(a) using the manuscript’s self-twist definition of CM and
allowing imprimitive characters on the right. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1600000

namespace Paper60.Twist
noncomputable section

open Paper60.OggPort HeckeRing.GL2 ModularFormClass Representation Polynomial
open TauCeti Paper60.CMBridgeWork.DimensionBridge ModularCurve Paper60.OggHecke
open scoped ModularForm TensorProduct

local notation "Qb" => AlgebraicClosure ℚ
local notation "Gal" => (Qb ≃ₐ[ℚ] Qb)
variable {N R : ℕ} [NeZero N] [NeZero R] (F : Newform N 2) (G : Newform R 2)
  (p : ℕ) [Fact p.Prime] (ι : ℂ ≃+* PadicAlgCl p)
local notation "k" => PadicAlgCl p

open Paper60.CharacterHeckeWork.CM570

/-- Equality as newforms includes equality of the exact levels. -/
def TwistBy {m : ℕ} [NeZero m] (ψ : DirichletCharacter ℂ m) : Prop :=
  R = F.primitiveTwistLevel ψ ∧
  (⇑G.toCuspForm : UpperHalfPlane → ℂ) = ⇑(F.primitiveTwist ψ).toCuspForm

/-- The nontrivial direction uses strong multiplicity one, just as in
`IdealCharacters.hasCMBy_of_inert_away`. The nebentypus may be arbitrary. -/
theorem cm_iff_twist {d : ℕ} (hd : Int.IsFundamentalDiscr (-(d : ℤ))) :
    letI : NeZero d := neZero_of_fundamental hd
    HasCMBy F d ↔ TwistBy F F (cmChar hd) := by
  let : NeZero d := neZero_of_fundamental hd
  constructor
  · intro h
    refine F.level_eq_primitiveTwistLevel_and_coe_eq_primitiveTwist (cmChar hd) F
      (L := N * (-(d : ℤ)).natAbs) (dvd_mul_right _ _) (dvd_mul_right _ _) (dvd_mul_left _ _)
      ?_ (S := ∅) ?_
    · ext u
      simp only [MonoidHom.mul_apply, Units.val_mul, MonoidHom.pow_apply, MonoidHom.comp_apply,
        Units.val_pow_eq_pow_val, MulChar.coe_toUnitHom, cmChar_unit_sq, mul_one]
    · intro q hq hqL _
      obtain ⟨hqN,hqd⟩ := Nat.coprime_mul_iff_right.mp hqL
      rw [cmChar_natCast]
      rcases kroneckerSym_trichotomy (-(d : ℤ)) q with hz | ho | hn
      · have hu := cmChar_unit_ne_zero hd (ZMod.unitOfCoprime q hqd)
        rw [ZMod.coe_unitOfCoprime, cmChar_natCast, hz, Int.cast_zero] at hu
        exact (hu rfl).elim
      · rw [ho, Int.cast_one, one_mul]
      · rw [h q hq (hq.coprime_iff_not_dvd.mp hqN) hn, mul_zero]
  · rintro ⟨_,he⟩ q hq hqN hk
    have hc : q.Coprime (-(d : ℤ)).natAbs := by
      have hg : (-(d : ℤ)).gcd q = 1 := by
        by_contra hn
        have := kroneckerSym_eq_zero_iff.mpr hn
        rw [hk] at this
        contradiction
      rw [Int.gcd, Int.natAbs_natCast, Nat.gcd_comm] at hg
      exact Nat.coprime_iff_gcd_eq_one.mpr hg
    refine F.qExpansion_coeff_eq_zero_of_coe_primitiveTwist_eq (cmChar hd) he.symm hq
      (hq.coprime_iff_not_dvd.mpr hqN) hc ?_
    rw [cmChar_natCast, hk]
    norm_num

/-- The CM condition of §§2–3, stated as equality with the newform twisted by
the quadratic character of an imaginary quadratic field. -/
def CM : Prop :=
  ∃ (d : ℕ) (hd : Int.IsFundamentalDiscr (-(d : ℤ))),
    letI : NeZero d := neZero_of_fundamental hd
    TwistBy F F (cmChar hd)

theorem cm_iff : CM F ↔ ∃ d : ℕ, Int.IsFundamentalDiscr (-(d : ℤ)) ∧ HasCMBy F d := by
  constructor
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,(cm_iff_twist F hd).mpr h⟩
  · rintro ⟨d,hd,h⟩
    exact ⟨d,hd,(cm_iff_twist F hd).mp h⟩

/-- Paper 60, Lemma 3.1(a), with no primitivity condition on ψ. -/
theorem lemma31a_twist (hn : ¬ CM F)
    (L : IntermediateField ℚ Qb) [FiniteDimensional ℚ L] [IsGalois ℚ L] :
    Nonempty (Representation.Equiv
        ((realization F p ι).ρ.comp L.fixingSubgroup.subtype)
        ((realization G p ι).ρ.comp L.fixingSubgroup.subtype)) ↔
      ∃ (m : ℕ) (hm : 0 < m),
        letI : NeZero m := ⟨hm.ne'⟩
        ∃ (κ : CyclotomicField m ℚ →ₐ[ℚ] Qb) (ψ : DirichletCharacter ℂ m),
          TwistBy F G ψ ∧ L.fixingSubgroup ≤ (dirichletGaloisCharacter ψ ι.toRingHom κ).ker := by
  constructor
  · intro h
    obtain ⟨m,hm,κ,ψ,_,hr,hg,hker⟩ :=
      (lemma31a F G p ι (mt (cm_iff F).mpr hn) L).mp h
    exact ⟨m,hm,κ,ψ,⟨hr,hg⟩,hker⟩
  · rintro ⟨m,hm,κ,ψ,⟨hr,hg⟩,hker⟩
    let : NeZero m := ⟨hm.ne'⟩
    let A := realization F p ι
    let B := realization G p ι
    let χ := dirichletGaloisCharacter ψ ι.toRingHom κ
    have hs : (scalarTwist A.ρ χ).IsSemisimpleRepresentation :=
      (scalarTwistSubrepresentationOrderIso A.ρ χ).complementedLattice_iff.mpr A.attached.semisimple
    have he := twist_character F G ι.toRingHom A.ρ B.ρ A.attached.goodTrace B.attached.goodTrace
      A.attached.continuous_character B.attached.continuous_character κ ψ hr hg
    obtain ⟨e⟩ := equiv_of_character_eq (scalarTwist A.ρ χ) B.ρ A.attached.rank B.attached.rank
      hs B.attached.semisimple he
    exact restrict_of_twist_equiv A.ρ B.ρ L.fixingSubgroup χ hker e

#print axioms cm_iff_twist
#print axioms cm_iff
#print axioms lemma31a_twist

end
end Paper60.Twist

