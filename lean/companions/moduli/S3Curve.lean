import S3Full

/-! Geometric automorphisms of the marked rational model. The action of
Galois is conjugation on the points Spec Qbar → X over Spec ℚ. -/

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

abbrev CurveAut := { u : (M).C ≅ (M).C // u.hom ≫ (M).toBase = (M).toBase }

def points (u : CurveAut R) : Pt → Pt := applyAut R u.val u.property

theorem points_injective : Function.Injective (points R) := by
  intro u v h
  apply Subtype.ext
  apply Fixed.iso_ext M u.val v.val u.property v.property
  intro x
  have he := congrFun h (R.fibre.coordinates x)
  unfold points applyAut at he
  simp only [Equiv.symm_apply_apply, Equiv.apply_eq_iff_eq] at he
  exact congrArg (M).pointEquivPlace he

theorem action_injective : Function.Injective (fun a : Ga => action R a) := by
  intro a b h
  have he (P : Place Qbar Fa) : a⁻¹ • P = b⁻¹ • P := by
    have e : action R a (R.points P) = action R b (R.points P) := congrFun h _
    rw [action_points, action_points, R.points.injective.eq_iff] at e
    exact e
  have hc : b * a⁻¹ = 1 := by
    apply Paper60.Specialization.eq_one_of_fixes_places (intermediateFourierFieldGenerators N Δ).1
    intro P
    rw [mul_smul, he, smul_inv_smul]
  exact (mul_inv_eq_one.mp hc).symm

def pull (u : CurveAut R) : Ga := (exists_action R u.val u.property).choose
theorem points_pull (u : CurveAut R) : points R u = action R (pull R u) :=
  (exists_action R u.val u.property).choose_spec

def curve (a : Ga) : CurveAut R :=
  ⟨(action_algebraic R a).choose, (action_algebraic R a).choose_spec.choose⟩
theorem points_curve (a : Ga) : points R (curve R a) = action R a :=
  (action_algebraic R a).choose_spec.choose_spec

theorem pull_curve (a : Ga) : pull R (curve R a) = a :=
  action_injective R ((points_pull _ _).symm.trans (points_curve R a))
theorem curve_pull (u : CurveAut R) : curve R (pull R u) = u :=
  points_injective R ((points_curve _ _).trans (points_pull R u).symm)

def pullEquiv : CurveAut R ≃ Ga := ⟨pull R, curve R, curve_pull R, pull_curve R⟩

/-- Left to right composition on schemes. -/
def thenAut (u v : CurveAut R) : CurveAut R :=
  ⟨u.val.trans v.val, by
    change (u.val.hom ≫ v.val.hom) ≫ _ = _
    rw [Category.assoc, v.property, u.property]⟩

theorem then_points (u v : CurveAut R) :
    points R (thenAut R u v) = points R v ∘ points R u := by
  funext x
  unfold points applyAut
  simp only [Function.comp_apply, Equiv.symm_apply_apply]
  apply congrArg R.fibre.coordinates
  exact Subtype.ext (Category.assoc _ _ _).symm

theorem then_pull (u v : CurveAut R) :
    pull R (thenAut R u v) = pull R u * pull R v := by
  apply action_injective R
  change action R _ = action R _
  rw [← points_pull, then_points, points_pull, points_pull]
  funext x
  obtain ⟨P,rfl⟩ := R.points.surjective x
  simp only [Function.comp_apply,action_points,push,mul_inv_rev,map_mul,mul_smul]

def conjugate (s : Gal) (u : CurveAut R) := curve R (c s (pull R u))

theorem conjugate_points (s : Gal) (u : CurveAut R) :
    points R (conjugate R s u) = act R s ∘ points R u ∘ act R s⁻¹ := by
  rw [conjugate, points_curve, points_pull, conjugate_action]

def diamond (d : (ZMod N)ˣ) := curve R (D d)⁻¹

theorem diamond_points (d : (ZMod N)ˣ) :
    points R (diamond R d) = Weber.move R d := by
  rw [diamond, points_curve]
  funext x
  rw [action, push, inv_inv]
  rfl

theorem diamond_inverse (d : (ZMod N)ˣ) : diamond R d⁻¹ = curve R (D d) := by
  rw [diamond, map_inv, inv_inv]

#print axioms pullEquiv
#print axioms conjugate_points
#print axioms diamond_points
end
end Paper60.SectionThree

