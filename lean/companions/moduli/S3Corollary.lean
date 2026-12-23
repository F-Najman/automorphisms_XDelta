import S3Induced
import S3FixedFourier
import S3Invariant

/-! Faithfulness on the non-CM factor and descent of the curve automorphism,
using Proposition 3.2 and Lemma 3.3. -/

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
    (C : Factor I.fourier A.op) (g : ℕ) [SmoothOfRelativeDimension g C.b]
    (hcm : 2 * g < Analytic.genus (gammaDelta N Δ) - 1)

theorem composition (u v : CurveAut R) :
    onFactor R I A B (thenAut R u v) =
      compPt (onFactor R I A B u) (onFactor R I A B v) := by
  apply restriction_ext I A B
  intro z
  rw [← schemeHomOverComp_assoc, onFactor, onFactor, onFactor, restriction_pts,
    restriction_pts, restriction_pts, then_pull]
  change move _ _ = move _ (move _ _)
  rw [move_mul]
  rfl

include C hcm in
theorem faithful : Function.Injective (onFactor R I A B) := by
  intro u v huv
  apply (pullEquiv R).injective
  change pull R u = pull R v
  by_contra hn
  let : SmoothOfRelativeDimension (Module.finrank ℂ (nonCMSubspace Δ)) B.b :=
    B.other_dimension (A := A)
  have hc := bound I A C g hcm
  have hsum := Fixed.dimension_sum Δ
  have hg : 2 ≤ genusFF Qbar (xHFunctionFieldBar N Δ) := by
    rw [Specialization.genusFF_eq_analyticGenus]
    omega
  have ne : pull R v * (pull R u)⁻¹ ≠ 1 := fun e => hn (mul_inv_eq_one.mp e).symm
  have hd : genusFF Qbar (xHFunctionFieldBar N Δ) + 1 <
      2 * Module.finrank ℂ (nonCMSubspace Δ) := by
    rw [Specialization.genusFF_eq_analyticGenus]
    omega
  apply hd.not_ge
  refine Fixed.lemma33 B.law B.comm B.abelian (Module.finrank ℂ (nonCMSubspace Δ))
    (intermediateFourierFieldGenerators N Δ).1 hg _ ne (fun x => (B.points x).val)
    (Subtype.val_injective.comp B.points.injective) ?_ ?_
  · intro x y
    rw [B.points_add]
    rfl
  · intro x
    have e := congrArg (fun f => (B.points (compPt x f)).val) huv
    dsimp only [onFactor] at e
    rw [restriction_pts,restriction_pts] at e
    rw [mul_smul, smul_eq_iff_eq_inv_smul]
    exact e

theorem act_mul (s t : Gal) (x : Pt) : act R (s * t) x = act R s (act R t x) := by
  obtain ⟨P,rfl⟩ := R.points.surjective x
  rw [act_points, act_points, act_points, map_mul, mul_smul]

theorem conjugate_mul (s t : Gal) (u : CurveAut R) :
    conjugate R (s * t) u = conjugate R s (conjugate R t u) := by
  apply points_injective R
  funext x
  simp only [conjugate_points, Function.comp_apply, mul_inv_rev, act_mul]

include C hcm in
/-- Corollary 3.4. The intermediate field is K itself and the identification
is a commuting square of scheme morphisms. Every lift of the square works. -/
theorem corollary34 (u : CurveAut R) :
    DefinedOverK R u ∧
    (∀ s t : Gal, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t →
      conjugate R s u = conjugate R t u) ∧
    ∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
      thenAut R (thenAut R (diamond R d⁻¹) u) (diamond R d) = conjugate R s u := by
  obtain ⟨B⟩ := (I.fourier.both_algebraic I.all_generators A).2.factor
  have hf := faithful R I A B C g hcm
  obtain ⟨ha,hb,-⟩ := geometric32 R I A B u
  have hi (s : Gal) (hs : levelCyclotomicCharacter N κ s = 1) :
      conjugate R s u = u := hf (ha s hs)
  refine ⟨definedOverK_of_invariant R u hi, ?_, ?_⟩
  · intro s t h
    have e := hi (t⁻¹ * s) (by rw [map_mul,map_inv,h,inv_mul_cancel])
    simpa only [← conjugate_mul, mul_inv_cancel_left] using
      congrArg (conjugate R t) e
  · intro d s hs
    apply hf
    rw [composition, composition, hb d s hs]

#print axioms faithful
#print axioms corollary34
end
end Paper60.SectionThree

