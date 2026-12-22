import WeberRamification

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge
open CongruenceSubgroup Matrix Matrix.SpecialLinearGroup MulAction
open TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups UpperHalfPlane Manifold Classical

noncomputable section

namespace Paper60.Weber

open Paper60.Arithmetic Paper60.Weighted NeronModelInfra
open WeierstrassCurve
open Paper60.OggHecke ModularCurve AlgebraicCurve
attribute [local instance high] RatFunc.instAlgebraOfPolynomial

local notation "Qbar" => AlgebraicClosure ℚ
variable {N ℓ : ℕ} [NeZero N] [Fact ℓ.Prime] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "G" => Analytic.projectiveGroup ΓΔ
local notation "qG" => (fun τ : ℍ => ofQuotient (Γ := G) (Quotient.mk'' τ))

local notation "Y" => Subgroup.CompactifiedQuotient (Analytic.projectiveGroup (sourceGroup N ℓ Δ))
variable {ι : Qbar →ₐ[ℚ] ℂ} {z : ℍ}
    (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (a : Pair N Δ) (p : Presentation ι a.E a.mark z)

/-- Two kernels on a fixed marked pair give the same triple if a marked
automorphism over the algebraic closure carries one kernel to the other. -/
def kernelSetoid (ℓ : ℕ) : Setoid (a.Kernels ℓ) where
  r C B := ∃ e : BarIso a.mark a.mark,
    e.e '' (C.val : Set a.E.toAffine.Point) = (B.val : Set a.E.toAffine.Point)
  iseqv := by
    constructor
    · intro C
      exact ⟨⟨AddEquiv.refl _, id_mem_rationalHomSet Qbar a.E, id_mem_rationalHomSet Qbar a.E,
        Set.image_id _⟩, Set.image_id _⟩
    · rintro C B ⟨e,h⟩
      exact ⟨⟨e.e.symm, e.backward, e.forward, by
        conv_lhs => rw [← e.marked, Set.image_image]
        simp⟩,
        by rw [← h,Set.image_image]; simp⟩
    · rintro C B A ⟨e,h⟩ ⟨f,k⟩
      exact ⟨⟨e.e.trans f.e, WeierstrassCurve.comp_mem_rationalHomSet Qbar a.E a.E a.E e.forward f.forward,
        WeierstrassCurve.comp_mem_rationalHomSet Qbar a.E a.E a.E f.backward e.backward, by
          change (fun x => f.e (e.e x)) '' a.mark.val = a.mark.val
          rw [← Set.image_image, e.marked, f.marked]⟩, by
        change (fun x => f.e (e.e x)) '' (C.val : Set a.E.toAffine.Point) = _
        rw [← Set.image_image, h, k]⟩

abbrev Triples (ℓ : ℕ) := Quotient (kernelSetoid a ℓ)

def tripleClass (C : a.Kernels ℓ) : Triples a ℓ := Quotient.mk _ C

omit [Fact ℓ.Prime] in
theorem triple_eq (B C : a.Kernels ℓ) :
    tripleClass a C = tripleClass a B ↔
      ∃ e : BarIso a.mark a.mark,
        e.e '' (C.val : Set a.E.toAffine.Point) = (B.val : Set a.E.toAffine.Point) :=
  Quotient.eq

include hs p hg in
theorem triple_iff (C B : a.Kernels ℓ) :
    tripleClass a C = tripleClass a B ↔
      firstPoint Δ hg z (p.lines ℓ C) = firstPoint Δ hg z (p.lines ℓ B) := by
  rw [triple_eq, eq_comm (a := firstPoint _ _ _ _), firstPoint_iff hg hs]
  exact p.orbits C B

/-- All points of the first fibre, with their actual identification at elliptic points. -/
def triples (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (a : Pair N Δ)
    (p : Presentation ι a.E a.mark z) :
    Triples a ℓ ≃ {y : Y // firstProjection N ℓ Δ y = qG z} := by
  let f : a.Kernels ℓ → {y : Y // firstProjection N ℓ Δ y = qG z} := fun C =>
    ⟨firstPoint Δ hg z (p.lines ℓ C), (firstPoint_weight hg hs z _).1⟩
  let g : Triples a ℓ → {y : Y // firstProjection N ℓ Δ y = qG z} :=
    Quotient.lift f fun C B h => Subtype.ext ((triple_iff hg hs a p C B).mp (Quotient.sound h))
  refine Equiv.ofBijective g ⟨?_,?_⟩
  · intro x y
    refine Quotient.inductionOn₂ x y fun C B h => ?_
    exact (triple_iff hg hs a p C B).mpr (congrArg Subtype.val h)
  · rintro ⟨y,hy⟩
    obtain ⟨c,rfl⟩ := branch_surj hg z y hy
    refine ⟨tripleClass a ((p.lines ℓ).symm (branchEquiv Δ hg z c)),Subtype.ext ?_⟩
    change firstPoint Δ hg z (p.lines ℓ ((p.lines ℓ).symm (branchEquiv Δ hg z c))) = branch z c
    rw [Equiv.apply_symm_apply, firstPoint, Equiv.symm_apply_apply]

theorem triple_weight (C : a.Kernels ℓ) :
    localMultiplicity (firstProjection N ℓ Δ) (triples hg hs a p (tripleClass a C)).val =
      Nat.card {B : a.Kernels ℓ // tripleClass a C = tripleClass a B} := by
  exact (p.local_weight hg hs C).trans
    (Nat.card_congr (Equiv.subtypeEquivProp (funext fun B => propext (triple_eq a B C).symm)))

variable (R : RationalCurve N Δ κ) {L : CurveModel ℚ (RatFunc ℚ)} (J : JMap N Δ κ R.model L)

/-- The marked second leg on a triple is the point of the quotient pair. -/
theorem triple_second (C : a.Kernels ℓ) (b : Pair N Δ) :
    analyticDiamond N Δ (goodPrimeDiamondRepresentative N ℓ hg)
      (secondProjection N ℓ Δ hg (triples hg hs a p (tripleClass a C)).val) =
        realize ι R (moduli R hs J ι b.cls).val ↔ Nonempty (BarIsogeny a.mark C.val b.mark) := by
  obtain ⟨w,hw,⟨q⟩⟩ := pairPoint_spec R hs ι b
  rw [moduli_apply,hw]
  exact (secondPoint_iff hg hs z (p.lines ℓ C) w).trans (p.isogeny_iff q C)

end Paper60.Weber
