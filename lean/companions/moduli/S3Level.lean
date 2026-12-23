import S3Descent

/-! The actual intermediate base change to the cyclotomic field. -/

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

omit [NeZero N] in
theorem base_composite (ι : CyclotomicField N ℚ →ₐ[ℚ] Qbar) :
    Spec.map (CommRingCat.ofHom ι.toRingHom) ≫ j = Arithmetic.base := by
  rw [Arithmetic.base, ← Spec.map_comp]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext ι.commutes))

theorem geometric_pullback : IsPullback R.projection rY xQ Arithmetic.base := by
  let := R.fibre.iso
  refine IsPullback.of_iso_pullback ⟨?_⟩ (asIso R.fibre.e) rfl R.fibre.overBase
  rw [RationalCurve.projection, Category.assoc, pullback.condition,
    ← Category.assoc, R.fibre.overBase]

abbrev levelCurve := pullback xQ j
abbrev levelBase : levelCurve R ⟶ Spec (CommRingCat.of K) := pullback.snd xQ j
abbrev toRational : levelCurve R ⟶ R.model.C := pullback.fst xQ j

def toLevel : Y ⟶ levelCurve R :=
  pullback.lift R.projection (rY ≫ i)
    (by rw [Category.assoc rY,base_composite,(geometric_pullback R).w])

theorem level_fst : toLevel R ≫ toRational R = R.projection := pullback.lift_fst _ _ _
theorem level_snd : toLevel R ≫ levelBase R = rY ≫ i := pullback.lift_snd _ _ _

theorem level_pullback : IsPullback (toLevel R) rY (levelBase R) i := by
  apply IsPullback.of_right _ (level_snd R) (IsPullback.of_hasPullback xQ j)
  rw [show toLevel R ≫ pullback.fst xQ j = _ from level_fst R, base_composite]
  exact geometric_pullback R

open Paper60.SectionThree.Descent

variable (s : Gal) (hs : ∀ a, s (κ a) = κ a)
def semilinear : Y ⟶ Y := shift κ.toRingHom (level_pullback R) s hs

theorem semilinear_projection : semilinear R s hs ≫ R.projection = R.projection := by
  rw [← level_fst, ← Category.assoc, semilinear, shift_fst]

theorem semilinear_base : semilinear R s hs ≫ rY = rY ≫ specAut s :=
  shift_snd _ _ _ _

local notation "BarPt" => SchemeHomOver (𝟙 Ω) rY

def translate (z : BarPt) : BarPt :=
  ⟨specAut s⁻¹ ≫ z.val ≫ semilinear R s hs, by
    rw [Category.assoc,Category.assoc,semilinear_base,← Category.assoc z.val,z.property,
      Category.id_comp,specAut_inv]⟩

theorem coordinates_translate (z : BarPt) :
    R.fibre.coordinates (translate R s hs z) = act R s⁻¹ (R.fibre.coordinates z) := by
  apply Subtype.ext
  change (specAut s⁻¹ ≫ z.val ≫ semilinear R s hs) ≫ R.projection =
    specAut s⁻¹ ≫ z.val ≫ R.projection
  rw [Category.assoc,Category.assoc,semilinear_projection]

#print axioms level_pullback
#print axioms coordinates_translate
end
end Paper60.SectionThree

