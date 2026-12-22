import CMFaithful
import Theorems.Thm_AlgebraicGeometry_SchemeHomOver_ext_of_forall_point_of_isReduced_of_isAlgClosed

/-! The two cross Hom groups in Paper 60 §2 vanish as groups of scheme homomorphisms. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false
namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

variable {X : Scheme.{0}} {f : X ⟶ base} {L : RelativeGroupLaw Qbar f}
    {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {E : JacobianPoints Δ L} {u w : AddMonoid.End (JH N Δ)}

omit [NeZero N] in
theorem JacobianPoints.of_hom (E : JacobianPoints Δ L) (a : SchemeHomOver f f)
    (ha : Respects L L a) :
    ∃ v, E.Algebraic v ∧ ∀ x, E.pts (v x) = compPt (E.pts x) a := by
  let v : AddMonoid.End (JH N Δ) :=
    { toFun := fun x => E.pts.symm (compPt (E.pts x) a)
      map_zero' := by
        apply E.pts.injective
        rw [E.pts.apply_symm_apply, E.one, Respects.one ha]
      map_add' := by
        intro x y
        apply E.pts.injective
        rw [E.pts.apply_symm_apply, E.add, ha, E.add, E.pts.apply_symm_apply, E.pts.apply_symm_apply] }
  have h (x) : E.pts (v x) = compPt (E.pts x) a := E.pts.apply_symm_apply _
  exact ⟨v, ⟨a, ha, fun x => (h x).symm⟩, h⟩

namespace Factor

variable (C : Factor E u) (D : Factor E w)

include C in
omit [NeZero N] in
theorem algebraic : E.Algebraic u :=
  ⟨compPt C.onto C.incl, Respects.comp C.incl_add C.onto_add, fun x => by
    rw [← schemeHomOverComp_assoc, C.act]⟩

/-- Zero means equality with the unit section pulled back to the source. -/
def NoMaps : Prop :=
  ∀ a : SchemeHomOver C.b D.b, Respects C.law D.law a → a = D.law.one C.b

omit [NeZero N] in
theorem onto_eq_zero (x : JH N Δ) (hx : u x = 0) :
    compPt (E.pts x) C.onto = C.law.one (𝟙 base) := by
  let : IsClosedImmersion C.incl.val := C.closed
  apply comp_inj C.incl (𝟙 base)
  change compPt (compPt _ _) _ = compPt _ _
  rw [C.act, hx, E.one, Respects.one C.incl_add]

theorem noMaps_of_central (m : ℤ) (hm : m ≠ 0)
    (sum : ∀ x, u x + w x = m • x) (orth : ∀ x, u (w x) = 0)
    (central : ∀ v, E.Algebraic v → ∀ x, v (u x) = u (v x)) : C.NoMaps D := by
  intro a ha
  obtain ⟨v, hv, act⟩ :=
    E.of_hom (compPt (compPt C.onto a) D.incl)
      (Respects.comp D.incl_add (Respects.comp ha C.onto_add))
  have eval (x : JH N Δ) :
      E.pts (v x) = compPt (compPt (compPt (E.pts x) C.onto) a) D.incl := by
    simp only [act, schemeHomOverComp_assoc]
  have killed (x : JH N Δ) : v (w x) = 0 := by
    apply E.pts.injective
    rw [eval, C.onto_eq_zero _ (orth x), Respects.one ha, Respects.one D.incl_add, E.one]
  have other (x : JH N Δ) : u (v x) = 0 := by
    have mem : v x ∈ w.range := by
      have hh := D.mem (compPt (compPt (E.pts x) C.onto) a)
      rwa [← eval, E.pts.symm_apply_apply] at hh
    obtain ⟨y, hy⟩ := mem
    rw [← hy]
    exact orth y
  have zero (x : JH N Δ) : v x = 0 := by
    obtain ⟨y, hy⟩ := CMOperator.divisible m hm x
    rw [← hy, ← sum, map_add, central v hv, other, killed, add_zero]
  let : Smooth C.b := C.abelian.smooth
  let : IsProper D.b := D.abelian.proper
  let : AlgebraicGeometry.IsReduced C.B := Smooth.isReduced_of_isReduced_of_isLocallyNoetherian C.b
  let : IsClosedImmersion D.incl.val := D.closed
  apply AlgebraicGeometry.SchemeHomOver.ext_of_forall_point_of_isReduced_of_isAlgClosed Qbar
  intro z
  obtain ⟨t, rfl⟩ := C.onto_surj z
  obtain ⟨x, rfl⟩ := E.pts.surjective t
  have h0 : compPt (compPt (E.pts x) C.onto) a = D.law.one (𝟙 base) := by
    apply comp_inj D.incl (𝟙 base)
    change compPt (compPt _ _) _ = compPt _ _
    rw [← eval, zero, E.one, Respects.one D.incl_add]
  let z := compPt (E.pts x) C.onto
  exact congrArg Subtype.val (h0.trans (D.law.one_natural _ _ z.1 z.2).symm)

end Factor

theorem no_cross_hom (hE : OpenAction E) (A : CMOperator Δ)
    (C : Factor E A.op) (D : Factor E (complement A.scale A.op)) :
    C.NoMaps D ∧ D.NoMaps C := by
  have cen (v) (hv : E.Algebraic v) (x) : v (A.op x) = A.op (v x) :=
    DFunLike.congr_fun (E.central hE A C.algebraic hv).eq.symm x
  have sum (x) : A.op x + complement A.scale A.op x = A.scale • x := by
    change A.op x + (A.scale • x - A.op x) = _
    abel
  have sq (x) : A.op (A.op x) = A.scale • A.op x := DFunLike.congr_fun A.identities.2 x
  constructor
  · apply C.noMaps_of_central D _ A.nonzero sum _ cen
    intro x
    change A.op (A.scale • x - A.op x) = 0
    rw [map_sub, map_zsmul, sq, sub_self]
  · apply D.noMaps_of_central C _ A.nonzero (fun x => (add_comm _ _).trans (sum x))
    · intro x
      change A.scale • A.op x - A.op (A.op x) = 0
      rw [sq, sub_self]
    · intro v hv x
      change v (A.scale • x - A.op x) = A.scale • v x - A.op (v x)
      rw [map_sub, map_zsmul, cen v hv]

variable {ℓ : ℕ} [Fact ℓ.Prime] (M : GoodReduction.Models N Δ ℓ)

/-- There is no field of definition, Galois action or torsion hypothesis on the
homomorphisms. Both factors are inside the actual generic fibre of the Fourier model. -/
theorem fourier_no_cross_hom (A : CMOperator Δ)
    (C : Factor (fourierPoints M) A.op)
    (D : Factor (fourierPoints M) (complement A.scale A.op)) :
    C.NoMaps D ∧ D.NoMaps C :=
  no_cross_hom (fourier_open M) A C D

/-- Both geometric assertions follow from algebraicity of the one integral operator.
In particular one need not realize all Hecke correspondences at once. -/
theorem fourier_geometric_cm (A : CMOperator Δ) (h : (fourierPoints M).Algebraic A.op) :
    ∃ (C : Factor (fourierPoints M) A.op)
      (D : Factor (fourierPoints M) (complement A.scale A.op)),
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      Nonempty (RealizesCM Δ C.law) ∧ C.NoMaps D ∧ D.NoMaps C := by
  have k : (fourierPoints M).Algebraic (complement A.scale A.op) := by
    rw [complement, sub_eq_add_neg]
    exact ((fourierPoints M).alg_id.zsmul A.scale).add h.neg
  obtain ⟨C⟩ := h.factor
  obtain ⟨D⟩ := k.factor
  exact ⟨C, D, C.dimension A.image_eq, ⟨C.realization A.image_eq⟩, fourier_no_cross_hom M A C D⟩

#print axioms fourier_no_cross_hom
#print axioms fourier_geometric_cm

end
end Paper60.CMComparison
