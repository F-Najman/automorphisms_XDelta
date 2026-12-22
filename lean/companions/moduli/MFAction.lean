import MFBaseChange
import MFMark

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ Δ' : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}
local notation "B" d:max => ↥(xHFunctionFieldBar N d)
local notation "K" d:max => ↥(twistedInvariants N d κ)
variable (h : Δ ≤ Δ') (R : RationalCurve N Δ κ) (S : RationalCurve N Δ' κ)

local notation "Pt" A:max => SchemeHomOver Arithmetic.base (A).model.toBase
local notation "geom" A:max => (A).fibre.model

open OneCorrespondence

local notation "Bar" A:max => SchemeHomOver (𝟙 (Spec (CommRingCat.of Qbar))) (geom A).toBase

theorem point_realization {L E : Type} [Field L] [Field E] [Algebra Qbar L] [Algebra Qbar E]
    {X : CurveModel Qbar L} {Y : CurveModel Qbar E} {φ : E →ₐ[Qbar] L}
    {hi : φ.toRingHom.IsIntegral} (f : Realization X Y φ hi)
    (x : SchemeHomOver (𝟙 _) X.toBase) :
    Y.pointEquivPlace ⟨x.val ≫ f.map, by rw [Category.assoc, f.overBase, x.property]⟩ =
      (X.pointEquivPlace x).restrictAlong φ hi := by
  obtain ⟨_,he⟩ := f.closed (pointEquivClosedPoint X.toBase x)
  exact he

theorem coordinates_places (x : Bar R) :
    R.points.symm (R.fibre.coordinates x) = (geom R).pointEquivPlace x := by
  change (geom R).pointEquivPlace (R.fibre.coordinates.symm (R.fibre.coordinates x)) = _
  rw [R.fibre.coordinates.symm_apply_apply]

theorem coordinates_forward (x : Bar R) :
    S.fibre.coordinates ⟨x.val ≫ (geometric h R S).map, by
      rw [Category.assoc,(geometric h R S).overBase,x.property]⟩ =
      pointMap h R S (integral_bar h) (R.fibre.coordinates x) := by
  apply S.points.symm.injective
  rw [coordinates_places, point_realization, pointMap, S.points.symm_apply_apply, coordinates_places]

/-- Pulling a point back to the geometric fibre and applying the map there
is the same as composing the original geometric point with the rational arrow. -/
theorem pointMap_val (x : Pt R) :
    (pointMap h R S (integral_bar h) x).val = x.val ≫ (rational h R S).map := by
  obtain ⟨x,rfl⟩ := R.fibre.coordinates.surjective x
  rw [← coordinates_forward]
  change (x.val ≫ (geometric h R S).map) ≫ S.projection =
    (x.val ≫ R.projection) ≫ (rational h R S).map
  rw [Category.assoc, Category.assoc, projection_commutes]

theorem post_place (u : CurveAut R) (x : Bar R) :
    (geom R).pointEquivPlace (post R u x) = push (pull R u) • (geom R).pointEquivPlace x := by
  rw [← coordinates_places, coordinates_post, points_pull, action, R.points.symm_apply_apply,
    coordinates_places]

theorem restrict_aut {L : Type} [Field L] [Algebra Qbar L] (a : L ≃ₐ[Qbar] L)
    (hi : a.toAlgHom.toRingHom.IsIntegral) (P : Place Qbar L) :
    P.restrictAlong a.toAlgHom hi = SemilinearAut.ofAlgAut a⁻¹ • P := by
  apply Place.ext
  rw [SemilinearAut.smul_toValuationSubring]
  ext f
  rw [ValuationSubring.mem_pointwise_smul_iff_inv_smul_mem, ← map_inv, inv_inv,
    SemilinearAut.ofAlgAut_smul]
  rfl

/-- The pullback detected on places is the actual generic-point homomorphism. -/
theorem pull_induces (u : CurveAut R) :
    Induces (geom R) (geom R) u.val.hom (pull R u).toRingHom := by
  let φ := (pull R u).toAlgHom
  have hf : FiniteAlong Qbar φ :=
    P2MW.S_ModularCurve_heckeDiamondInputsHAll.A2HDIH.finiteAlong_of_exists
      (intermediateFourierFieldGenerators N Δ).1
      ((intermediateFourierFieldGenerators N Δ).1.imp fun _ hx => hx.1) _
  have hi := P2MW.S_ModularCurve_heckeDiamondInputsHAll.A2HDIH.isIntegral_of_finiteAlong φ hf
  obtain ⟨p⟩ := realization (geom R) (geom R) φ hi hf
  have he : u.val.hom = p.map := by
    refine Fixed.hom_ext u.property p.overBase (fun x => ?_)
    exact congrArg Subtype.val ((geom R).pointEquivPlace.injective
      ((post_place R u x).trans ((point_realization p x).trans
        (restrict_aut (pull R u) hi _)).symm))
  rw [he]
  exact p.generic

/-- Equality of scheme maps is equivalent to commutation on the included Fourier functions. -/
theorem square_iff (u : CurveAut R) (v : CurveAut S) :
    u.val.hom ≫ (geometric h R S).map = (geometric h R S).map ≫ v.val.hom ↔
      ∀ f : B Δ', pull R u (fourierForget N h f) = fourierForget N h (pull S v f) := by
  rw [Induces.iff_eq ((pull_induces R u).comp (geometric h R S).generic)
    ((geometric h R S).generic.comp (pull_induces S v))]
  exact ⟨fun e f => DFunLike.congr_fun e f, fun e => RingHom.ext e⟩

end Paper60.Forget
