import S3Corollary

/-! All factors and induced endomorphisms may be taken on the Picard
scheme representing the actual marked curve, with the same point equivalence. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
open CategoryTheory AlgebraicGeometry NeronModelInfra
local notation "compPt" => NeronModelInfra.schemeHomOverComp
local notation "Pic" => PicModel ↥(xHFunctionFieldBar N Δ)
local notation "D" => arithmeticDiamond N Δ

open Paper60.Arithmetic Paper60.Weighted Paper60.OneCorrespondence
open GoodReductionJacobian
variable {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase
local notation "M" => R.fibre.model
local notation "c" => cyclotomicDiamondConj N Δ κ

open AlgebraicGeometry.RelPicard

theorem marked_jacobian : ∃ I : Pic, I.C = M := by
  have : IsCurveOver Qbar Fa :=
    (isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField Qbar N Δ).1
  have : Infinite (Place Qbar Fa) := (M).infinite_place
  obtain ⟨P⟩ : Nonempty (Place Qbar Fa) := inferInstance
  let s := (M).pointEquivPlace.symm P
  obtain ⟨T, a, b, hs, hp, hc, h0, h, pts, add, norm⟩ :=
    CurveModel.exists_representsRelSubPic_abelJacobi_of_isAlgClosed Qbar Fa M s
  refine ⟨⟨M, s, T, a, b, h0, h, ⟨hs, hp, ?_, ?_⟩, pts, add, norm⟩,rfl⟩
  · intro x
    have := isConnected_range (T.toBase.fiberι x).continuous
    rwa [Scheme.Hom.range_fiberι] at this
  · exact ⟨RepresentsRelSubPic.relativeGroupLaw (P := algEquivZeroGroupCut (M).toBase s) a⟩

variable (I L : PicModel ↥(xHFunctionFieldBar N Δ))

theorem identify : ∃ f : SchemeHomOver I.D.toBase L.D.toBase,
    Respects I.law L.law f ∧ ∀ x : J, compPt (I.pts x) f = L.pts x := by
  have : IsCurveOver Qbar Fa :=
    (isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField Qbar N Δ).1
  let σ : Ga := 1
  let φ := σ.toAlgHom
  have hi : φ.toRingHom.IsIntegral := RingHom.isIntegral_of_surjective _ σ.surjective
  obtain ⟨a, ha, h⟩ := I.push_hom L φ hi
  refine ⟨a,ha,fun x => ?_⟩
  obtain ⟨d,rfl⟩ := Pic0.mk_surjective x
  rw [h]
  apply congrArg L.pts
  apply congrArg Pic0.mk
  apply Subtype.ext
  have he := Divisor.pushforwardAlong_pullbackAlong_of_surjective φ hi σ.surjective
    (d : Divisor Qbar Fa)
  rw [Divisor.pullbackAlong_algEquiv_eq_ofAlgAut_smul σ hi, show σ = 1 from rfl, map_one,
    one_smul] at he
  exact he

theorem open_action : OpenAction I.fourier := by
  obtain ⟨L,hL⟩ := exists_fourier_model N Δ
  obtain ⟨u,hu,eu⟩ := identify I L
  obtain ⟨v,hv,ev⟩ := identify L I
  intro w hw
  apply hL w
  obtain ⟨f,hf,ef⟩ := hw
  refine ⟨compPt (compPt v f) u, hu.comp (hf.comp hv), fun x => ?_⟩
  change compPt (L.pts x) _ = L.pts (w x)
  rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, ev]
  exact (congrArg (fun z => compPt z u) (ef x)).trans (eu (w x))

/-- The arithmetic comparison can therefore be used with the same curve as
the geometric CM comparison. All the named objects of §3 exist together. -/
theorem simultaneous :
    ∃ (I : Pic) (A : CMOperator Δ) (C : Factor I.fourier A.op)
      (B : Factor I.fourier (complement A.scale A.op)),
      I.C = M ∧
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      SmoothOfRelativeDimension (Module.finrank ℂ (nonCMSubspace Δ)) B.b ∧
      Respects (C.law.prod B.law) I.law (C.addition B) ∧
      IsFinite (C.addition B).val ∧ Flat (C.addition B).val ∧ Surjective (C.addition B).val ∧
      C.NoMaps B ∧ B.NoMaps C := by
  obtain ⟨I,hI⟩ := marked_jacobian R
  obtain ⟨A⟩ := exists_cm_operator Δ
  obtain ⟨C,B,-,-,hc,hb,-,h⟩ := I.geometric_cm (open_action I) A
  exact ⟨I,A,C,B,hI,hc,hb,h⟩

#print axioms simultaneous
end
end Paper60.SectionThree

