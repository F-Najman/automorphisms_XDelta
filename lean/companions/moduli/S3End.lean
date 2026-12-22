import S3Picard
import S3FixedRestriction

/-! Proposition 3.2 as three equalities of morphisms on the non-CM factor. -/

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

local notation "base" => Spec (CommRingCat.of Qbar)
open GoodReductionJacobian

structure Operator {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ) where
  op : AddMonoid.End (JH N Δ)
  alg : ∀ I : PicModel ↥(xHFunctionFieldBar N Δ), I.fourier.Algebraic op

def aut (a : Ga) : Operator Δ := ⟨move a, fun I => move_algebraic I a⟩
def hecke (ℓ : ℕ) [Fact ℓ.Prime] : Operator Δ :=
  ⟨heckeOperatorHAlong Qbar N Δ ℓ, fun I => I.heckeAlong ℓ⟩

variable (I : PicModel ↥(xHFunctionFieldBar N Δ)) (v : Operator Δ)
def hom : SchemeHomOver I.D.toBase I.D.toBase := (v.alg I).choose
theorem hom_add : Respects I.law I.law (hom I v) := (v.alg I).choose_spec.1
theorem hom_pts (x : J) : compPt (I.pts x) (hom I v) = I.pts (v.op x) :=
  (v.alg I).choose_spec.2 x

omit [NeZero N] in
theorem hom_ext {f g : SchemeHomOver I.D.toBase I.D.toBase}
    (h : ∀ x : J, compPt (I.pts x) f = compPt (I.pts x) g) : f = g := by
  let : Smooth I.D.toBase := I.abelian.smooth
  let : IsProper I.D.toBase := I.abelian.proper
  let : AlgebraicGeometry.IsReduced I.D.P :=
    Smooth.isReduced_of_isReduced_of_isLocallyNoetherian I.D.toBase
  apply Subtype.ext
  apply Fixed.hom_ext (p := I.D.toBase) (q := I.D.toBase) f.2 g.2
  intro z
  obtain ⟨x, rfl⟩ := I.pts.surjective z
  exact congrArg Subtype.val (h x)

variable (A : CMOperator Δ) (B : Factor I.fourier (complement A.scale A.op))
local notation "res" => Fixed.restrict_hom B (hom I v) (hom_add I v) v.op
  (hom_pts I v) (complement_stable A v.alg)

def restriction : SchemeHomOver B.b B.b := (res).exists.choose
theorem restriction_add : Respects B.law B.law (restriction I v A B) :=
  (res).exists.choose_spec.1
theorem restriction_incl : compPt (restriction I v A B) B.incl = compPt B.incl (hom I v) :=
  (res).exists.choose_spec.2.1
theorem restriction_pts (z : SchemeHomOver (𝟙 base) B.b) :
    (B.points (compPt z (restriction I v A B))).val = v.op (B.points z).val :=
  (res).exists.choose_spec.2.2 z

theorem restriction_ext {f g : SchemeHomOver B.b B.b}
    (h : ∀ z : SchemeHomOver (𝟙 base) B.b,
      (B.points (compPt z f)).val = (B.points (compPt z g)).val) : f = g := by
  let : Smooth B.b := B.abelian.smooth
  let : IsProper B.b := B.abelian.proper
  let : AlgebraicGeometry.IsReduced B.B := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian B.b
  apply Subtype.ext
  apply Fixed.hom_ext (p := B.b) (q := B.b) f.2 g.2
  intro z
  exact congrArg Subtype.val (B.points.injective (Subtype.ext (h z)))

variable (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
local notation "c" => cyclotomicDiamondConj N Δ κ
local notation "onB" => (fun w : Operator Δ => restriction I w A B)

/-- Composition is written left to right. The positive diamond has pullback
(D d)⁻¹ on functions. In (b) the first morphism is the inverse diamond. -/
theorem proposition32 (a : Ga) :
    (∀ s : Gal, levelCyclotomicCharacter N κ s = 1 → onB (aut (c s a)) = onB (aut a)) ∧
    (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
      compPt (compPt (onB (aut (D d))) (onB (aut a))) (onB (aut (D d)⁻¹)) = onB (aut (c s a))) ∧
    ∀ (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N), ∀ s : Gal,
      levelCyclotomicCharacter N κ s = primeDiamond hg →
      compPt (onB (aut a)) (onB (hecke ℓ)) = compPt (onB (hecke ℓ)) (onB (aut (c s a))) := by
  refine ⟨fun s hs => restriction_ext I A B (fun z => ?_),
    fun d s hs => restriction_ext I A B (fun z => ?_),
    fun ℓ _ hg s hs => restriction_ext I A B (fun z => ?_)⟩
  · rw [restriction_pts, restriction_pts]
    exact (picard32 A κ a _ (B.points z).property).1 s hs
  · rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, restriction_pts, restriction_pts,
      restriction_pts, restriction_pts]
    have h := (picard32 A κ a _ (B.points z).property).2.1 d s hs
    rw [move_mul, move_mul] at h
    exact h
  · rw [← schemeHomOverComp_assoc, ← schemeHomOverComp_assoc, restriction_pts, restriction_pts,
      restriction_pts, restriction_pts]
    exact (picard32 A κ a _ (B.points z).property).2.2 ℓ hg s hs

#print axioms proposition32
#print axioms restriction_add
#print axioms restriction_incl
end
end Paper60.SectionThree

