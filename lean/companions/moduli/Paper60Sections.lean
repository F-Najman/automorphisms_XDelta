import S3Marked
import S3Coefficients

/-! The induced endomorphisms of the Jacobian and its complementary
factor are automorphisms. A version of Corollary 3.4 whose statement
mentions only the curve is included for reuse. -/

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

variable (I : PicModel ↥(xHFunctionFieldBar N Δ)) (A : CMOperator Δ)
    (B : Factor I.fourier (complement A.scale A.op))

omit [NeZero N] in
theorem move_inverse (a : Ga) (x : J) : move a⁻¹ (move a x) = x := by
  change (move a⁻¹ * move a) x = _
  rw [← move_mul, mul_inv_cancel]
  change SemilinearAut.ofAlgAut (1 : Ga)⁻¹ • x = x
  rw [inv_one, map_one, one_smul]

theorem hom_inverse (a : Ga) :
    (hom I (aut a)).val ≫ (hom I (aut a⁻¹)).val = 𝟙 I.D.P := by
  let e : SchemeHomOver I.D.toBase I.D.toBase := ⟨𝟙 _, Category.id_comp _⟩
  suffices h : compPt (hom I (aut a)) (hom I (aut a⁻¹)) = e from congrArg Subtype.val h
  apply hom_ext I
  intro x
  rw [← schemeHomOverComp_assoc, hom_pts, hom_pts]
  change I.pts (move a⁻¹ (move a x)) = _
  rw [move_inverse]
  exact Subtype.ext (Category.comp_id _).symm

theorem factor_inverse (a : Ga) :
    (restriction I (aut a) A B).val ≫ (restriction I (aut a⁻¹) A B).val = 𝟙 B.B := by
  let e : SchemeHomOver B.b B.b := ⟨𝟙 _, Category.id_comp _⟩
  suffices h : compPt (restriction I (aut a) A B) (restriction I (aut a⁻¹) A B) = e from
    congrArg Subtype.val h
  apply restriction_ext I A B
  intro x
  rw [← schemeHomOverComp_assoc, restriction_pts, restriction_pts]
  change move a⁻¹ (move a _) = _
  rw [move_inverse, show compPt x e = x from Subtype.ext (Category.comp_id _)]

theorem induced_isIso (u : CurveAut R) : IsIso (induced R I u).val :=
  ⟨(hom I (aut (pull R u)⁻¹)).val, hom_inverse I (pull R u),
    by simpa only [inv_inv,induced] using hom_inverse I (pull R u)⁻¹⟩

theorem onFactor_isIso (u : CurveAut R) : IsIso (onFactor R I A B u).val :=
  ⟨(restriction I (aut (pull R u)⁻¹) A B).val, factor_inverse I A B (pull R u),
    by simpa only [inv_inv,onFactor] using factor_inverse I A B (pull R u)⁻¹⟩

theorem marked34 (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) <
    Analytic.genus (gammaDelta N Δ) - 1) (u : CurveAut R) :
    (∃! v : levelCurve R ≅ levelCurve R, v.hom ≫ levelBase R = levelBase R ∧
      toLevel R ≫ v.hom = u.val.hom ≫ toLevel R) ∧
    (∀ s t : Gal, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t →
      conjugate R s u = conjugate R t u) ∧
    ∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
      thenAut R (thenAut R (diamond R d⁻¹) u) (diamond R d) = conjugate R s u := by
  obtain ⟨I,A,C,_,_,hc,_⟩ := simultaneous R
  let := hc
  exact corollary34 R I A C _ hcm u

#print axioms induced_isIso
#print axioms onFactor_isIso
#print axioms marked34
end
end Paper60.SectionThree

