import S3Level

/-! Passage from Galois invariance on geometric points to descent of
the scheme automorphism along the indicated projection. -/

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

open CategoryTheory.Limits
local notation "K" => CyclotomicField N ℚ
local notation "Ω" => Spec (CommRingCat.of Qbar)
local notation "i" => Spec.map (CommRingCat.ofHom κ.toRingHom)
local notation "j" => Spec.map (CommRingCat.ofHom (algebraMap ℚ (CyclotomicField N ℚ)))
local notation "xQ" => R.model.toBase
local notation "Y" => (M).C
local notation "rY" => (M).toBase

open Paper60.SectionThree.Descent

local notation "BarPt" => SchemeHomOver (𝟙 Ω) rY

def post (u : CurveAut R) (z : BarPt) : BarPt :=
  ⟨z.val ≫ u.val.hom, by rw [Category.assoc,u.property,z.property]⟩

theorem coordinates_post (u : CurveAut R) (z : BarPt) :
    R.fibre.coordinates (post R u z) = points R u (R.fibre.coordinates z) := by
  change _ = R.fibre.coordinates (post R u (R.fibre.coordinates.symm (R.fibre.coordinates z)))
  rw [R.fibre.coordinates.symm_apply_apply]

theorem act_inv (s : Gal) (x : Pt) : act R s (act R s⁻¹ x) = x := by
  obtain ⟨P,rfl⟩ := R.points.surjective x
  rw [act_points, act_points, map_inv, smul_inv_smul]

theorem invariant (u : CurveAut R) (s : Gal) (h : conjugate R s u = u) (x : Pt) :
    act R s (points R u x) = points R u (act R s x) := by
  have he := congrFun (conjugate_points R s u) (act R s x)
  rw [h, Function.comp_apply, Function.comp_apply, show act R s⁻¹ (act R s x) = x by
    simpa only [inv_inv] using act_inv R s⁻¹ x] at he
  exact he.symm

theorem invariant_scheme (u : CurveAut R) (s : Gal) (hs : ∀ a, s (κ a) = κ a)
    (h : conjugate R s⁻¹ u = u) :
    semilinear R s hs ≫ u.val.hom = u.val.hom ≫ semilinear R s hs := by
  have : IsIso (specAut s⁻¹) := ⟨specAut s, specAut_inv s, specAut_inv' s⟩
  apply Fixed.hom_ext (p := rY) (q := rY ≫ specAut s⁻¹)
  · rw [Category.assoc, ← Category.assoc u.val.hom, u.property, ← Category.assoc,
      semilinear_base, Category.assoc, specAut_inv', Category.comp_id]
  · rw [Category.assoc, ← Category.assoc (semilinear R s hs), semilinear_base, Category.assoc,
      specAut_inv', Category.comp_id, u.property]
  intro z
  have e : post R u (translate R s hs z) = translate R s hs (post R u z) := by
    apply R.fibre.coordinates.injective
    rw [coordinates_post, coordinates_translate, coordinates_translate, coordinates_post,
      invariant R u s⁻¹ h]
  apply (cancel_epi (specAut s⁻¹)).mp
  have he := congrArg Subtype.val e
  change (specAut s⁻¹ ≫ z.val ≫ semilinear R s hs) ≫ u.val.hom =
    specAut s⁻¹ ≫ (z.val ≫ u.val.hom) ≫ semilinear R s hs at he
  simpa only [Category.assoc] using he

/-- Descent over K is witnessed on X × Spec K, uniquely, with equality
of morphisms after composition with the scalar-extension projection. -/
def DefinedOverK (u : CurveAut R) : Prop :=
  ∃! v : levelCurve R ≅ levelCurve R,
    v.hom ≫ levelBase R = levelBase R ∧ toLevel R ≫ v.hom = u.val.hom ≫ toLevel R

theorem definedOverK_of_invariant (u : CurveAut R)
    (h : ∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → conjugate R s u = u) :
    DefinedOverK R u := by
  apply desc_iso κ.toRingHom (level_pullback R) u.val u.property
  intro s hs
  apply invariant_scheme R u s hs
  apply h
  rw [map_inv,(levelCyclotomicCharacter_eq_one_iff_fixes N κ s).mpr hs,inv_one]

#print axioms definedOverK_of_invariant
end
end Paper60.SectionThree

