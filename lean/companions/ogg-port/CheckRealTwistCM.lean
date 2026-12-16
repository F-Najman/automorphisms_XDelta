import CheckRealTwistExclusion

/-! # Quadratic self-twists and CM for weight two

Translate the exclusion for real discriminants into the character
criterion used in §3 and the all-good-primes CM predicate of §6.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open CongruenceSubgroup ModularFormClass HeckeRing.GL2 ModularCurve TauCeti
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

open AlgebraicCurve Paper60.OggHecke CMBridgeWork.DimensionBridge

variable {N : ℕ} [NeZero N] {ε : DirichletCharacter ℂ N} {f : CuspForm (Gamma1 N) 2}

/-- A classical self-twist is detected by an imaginary quadratic field. -/
theorem hasQuadraticDirichletSelfTwist_iff_hasImaginaryTwist
    (hf : CuspForm.IsEigenformWith ε f) :
    HasQuadraticDirichletSelfTwist f ↔ HasImaginaryTwist f := by
  constructor
  · intro h
    obtain ⟨d, hd, hsize, B, hB⟩ := exists_inert_vanishing_of_dirichletSelfTwist h
    refine ⟨d, hd, ?_, B, hB⟩
    by_contra! hpos
    obtain ⟨q, hq, hqN, hqB, hs, hne⟩ :=
      RealTwist.exists_inert_nonzero hf hd (by omega) B
    exact hne (hB q hq hqN hqB hs)
  · rintro ⟨d, hd, hd₀, B, hB⟩
    have := hd.emod_four_eq_zero_or_one
    exact hasQuadraticDirichletSelfTwist_of_inert_vanishing hd (by omega) B hB

/-- For an actual newform, vanishing away from finitely many primes
upgrades to vanishing at every good inert prime. -/
theorem newform_selfTwist_iff_cm (F : Newform N 2) :
    HasQuadraticDirichletSelfTwist F.toCuspForm ↔
      ∃ D : ℕ, Int.IsFundamentalDiscr (-(D : ℤ)) ∧ HasCMBy F D := by
  rw [hasQuadraticDirichletSelfTwist_iff_hasImaginaryTwist
    (flt_isEigenformWith_of_tauceti_newform F)]
  constructor
  · rintro ⟨d, hd, hd₀, B, hB⟩
    have he : -(d.natAbs : ℤ) = d := by omega
    have hd' : Int.IsFundamentalDiscr (-(d.natAbs : ℤ)) := by rwa [he]
    refine ⟨d.natAbs, hd', ?_⟩
    apply CMBridgeWork.IdealCharacters.hasCMBy_of_inert_away hd' F B
    intro q hq hqL hqB hs
    rw [he] at hs
    exact hB q hq hqL hqB hs
  · rintro ⟨D, hd, hc⟩
    have hne := hd.ne_zero
    refine ⟨-(D : ℤ), hd, by omega, ∅, fun q hq hqL _ hs => ?_⟩
    exact hc q hq (hq.coprime_iff_not_dvd.mp hqL) hs

theorem packetCMUpperBound (Δ : Subgroup (ZMod N)ˣ) : PacketCMUpperBound Δ :=
  packetCMUpperBound_of_excludeRealTwists (excludeRealTwists Δ)

namespace IntermediateTatePrimitivePacket

variable {H : Subgroup (ZMod N)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
  {a : IntermediateTateEigencharacters N H S p (PadicAlgCl p)}
  (P : IntermediateTatePrimitivePacket (M := N) (H := H) (S := S) (p := p)
    (k := PadicAlgCl p) hS a)

theorem selfTwist_iff_imaginary (hp : ¬ p ∣ N) :
    P.HasQuadraticSelfTwist ↔ HasImaginaryTwist P.form :=
  (P.hasQuadraticSelfTwist_iff_hasQuadraticDirichletSelfTwist
    (continuous_padicInt_algebraMap_padicAlgCl p) (P.irreducible hp)).trans
      (hasQuadraticDirichletSelfTwist_iff_hasImaginaryTwist P.isPrimitive.isEigenformWith)

/-- The absolute irreducibility over number fields needed for Lemma 3.1(a),
on the actual primitive Tate constituent. -/
theorem irreducibleOnOpen_of_nonCM (hp : ¬ p ∣ N) (hn : ¬ HasImaginaryTwist P.form)
    (D : Subgroup (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ)) (hd : IsOpen (D : Set (AlgebraicClosure ℚ ≃ₐ[ℚ] AlgebraicClosure ℚ))) :
    Representation.IsIrreducible (V := P.Space) (P.rep.comp D.subtype) :=
  P.irreducibleOnOpen (continuous_padicInt_algebraMap_padicAlgCl p)
    (P.irreducible hp) (mt (P.selfTwist_iff_imaginary hp).mp hn) D hd

end IntermediateTatePrimitivePacket

#print axioms hasQuadraticDirichletSelfTwist_iff_hasImaginaryTwist
#print axioms newform_selfTwist_iff_cm
#print axioms packetCMUpperBound
#print axioms IntermediateTatePrimitivePacket.selfTwist_iff_imaginary
#print axioms IntermediateTatePrimitivePacket.irreducibleOnOpen_of_nonCM

end

end Paper60.OggPort
