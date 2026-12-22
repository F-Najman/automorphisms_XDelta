import S3FixedJacobian
import Theorems.Thm_AlgebraicCurve_CurveModel_infinite_place

/-! # Paper 60, Lemma 3.3 on smooth proper curves

We use the covariant action on the Jacobian. Its value on the class of
a divisor of degree zero is the class obtained by moving each point by
the given scheme automorphism of the curve. -/

set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Fixed

open AlgebraicCurve CategoryTheory AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open scoped Classical
noncomputable section

local notation "compPt" => NeronModelInfra.schemeHomOverComp
variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]
local notation "base" => Spec (CommRingCat.of K)

theorem exists_jacobian (hF : TauCeti.IsFunctionField K F) (C : CurveModel K F) :
    ∃ s : SchemeHomOver (𝟙 base) C.toBase, Nonempty (Jacobian C s) := by
  obtain ⟨x, ht, _⟩ := hF
  have : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x ht
  have : Infinite (Place K F) := C.infinite_place
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  exact ⟨C.pointEquivPlace.symm P, Jacobian.exists_on _ _⟩

namespace Jacobian
variable {C : CurveModel K F} {s : SchemeHomOver (𝟙 (Spec (CommRingCat.of K))) C.toBase}
    (J : Jacobian C s) (hF : TauCeti.IsFunctionField K F)
    (v : C.C ≅ C.C) (hv : v.hom ≫ C.toBase = C.toBase)

/-- Move a geometric point by the curve automorphism `v`. -/
def move (v : C.C ≅ C.C) (hv : v.hom ≫ C.toBase = C.toBase) (P : Place K F) : Place K F :=
  C.pointEquivPlace ⟨(C.pointEquivPlace.symm P).1 ≫ v.hom, by
    rw [Category.assoc, hv]; exact (C.pointEquivPlace.symm P).2⟩

/-- An automorphism over K respecting the group law and carrying each degree-zero
divisor class to the class of the divisor with its points moved by `v`. -/
def Induced (u : J.D.P ≅ J.D.P) : Prop :=
  (∃ h : u.hom ≫ J.D.toBase = J.D.toBase, IsHom J.law J.law u.hom h) ∧
  ∀ d : Divisor.degZero (K := K) (F := F), ∃ e : Divisor.degZero (K := K) (F := F),
    (e : Divisor K F) = Finsupp.mapDomain (move v hv) d.val ∧
      (J.pts (Pic0.mk d)).1 ≫ u.hom = (J.pts (Pic0.mk e)).1

theorem induced_iff (σ : F ≃ₐ[K] F)
    (hσ : ∀ x : SchemeHomOver (𝟙 base) C.toBase,
      C.pointEquivPlace ⟨x.1 ≫ v.hom, by rw [Category.assoc, hv]; exact x.2⟩ =
        SemilinearAut.ofAlgAut σ • C.pointEquivPlace x) (u : J.D.P ≅ J.D.P) :
    J.Induced v hv u ↔
      (∃ h : u.hom ≫ J.D.toBase = J.D.toBase, IsHom J.law J.law u.hom h) ∧
      ∀ x, (J.pts x).1 ≫ u.hom = (J.pts (σ • x)).1 := by
  have hm : move v hv = ((σ • ·) : Place K F → Place K F) := by
    funext P
    rw [move, hσ, Equiv.apply_symm_apply]
    rfl
  unfold Induced
  refine and_congr_right (fun _ => ?_)
  constructor
  · intro h x
    obtain ⟨d,rfl⟩ := Pic0.mk_surjective x
    obtain ⟨e, he, hx⟩ := h d
    rw [hm, ← Divisor.smul_def] at he
    have eq : e = Pic0.degZeroSMulHom σ d := Subtype.ext he
    rw [eq] at hx
    exact hx
  · intro h d
    refine ⟨Pic0.degZeroSMulHom σ d, ?_, h (Pic0.mk d)⟩
    rw [hm, ← Divisor.smul_def]
    rfl

include hF in
theorem existsUnique_induced : ∃! u, J.Induced v hv u := by
  have : IsCurveOver K F := by
    obtain ⟨x, ht, _⟩ := hF
    exact isCurveOver_of_isAlgClosed_of_transcendental x ht
  obtain ⟨σ, hσ⟩ :=
    CurveModel.exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
      K F C C v hv
  obtain ⟨u, hu, ha, he⟩ := J.automorphism σ
  refine ⟨u, (J.induced_iff v hv σ hσ u).mpr ⟨⟨hu, ha⟩, he⟩, ?_⟩
  intro u' hu'
  obtain ⟨⟨h, _⟩, h'⟩ := (J.induced_iff v hv σ hσ u').mp hu'
  let : Smooth J.D.toBase := J.abelian.smooth
  let : IsProper J.D.toBase := J.abelian.proper
  let : AlgebraicGeometry.IsReduced J.D.P :=
    Smooth.isReduced_of_isReduced_of_isLocallyNoetherian J.D.toBase
  apply Iso.ext
  apply hom_ext h hu
  intro x
  obtain ⟨y, rfl⟩ := J.pts.surjective x
  rw [h', he]

/-- Covariant action of `v` on the represented Jacobian. -/
def induced (hF : TauCeti.IsFunctionField K F) (v : C.C ≅ C.C)
    (hv : v.hom ≫ C.toBase = C.toBase) : J.D.P ≅ J.D.P :=
  (J.existsUnique_induced hF v hv).choose

theorem induced_spec : J.Induced v hv (J.induced hF v hv) :=
  (J.existsUnique_induced hF v hv).choose_spec.1

end Jacobian

/-- Lemma 3.3 of Paper 60. The inclusion of the abelian subvariety is a
closed immersion of group schemes. Its dimension is its smooth relative
dimension over the field, and being fixed is equality of morphisms. -/
theorem lemma33_geometric [CharZero K] (hF : TauCeti.IsFunctionField K F)
    (hg : 2 ≤ genusFF K F)
    {C : CurveModel K F} {s : SchemeHomOver (𝟙 base) C.toBase} (J : Jacobian C s)
    (v : C.C ≅ C.C) (hv : v.hom ≫ C.toBase = C.toBase) (hne : v ≠ Iso.refl _)
    {A : Scheme.{0}} {f : A ⟶ base} (L : RelativeGroupLaw K f)
    (hc : L.IsCommutative) (hA : AbelianSchemePropertyBundle K f)
    (d : ℕ) [SmoothOfRelativeDimension d f]
    (i : SchemeHomOver f J.D.toBase) [IsClosedImmersion i.val]
    (hi : IsHom L J.law i.val i.property)
    (hfix : i.val ≫ (J.induced hF v hv).hom = i.val) :
    2 * d ≤ genusFF K F + 1 := by
  obtain ⟨σ, hne', hσ⟩ := exists_algEquiv_ne_one C v hv hne
  have hact := ((J.induced_iff v hv σ hσ _).mp (J.induced_spec hF v hv)).2
  let j := fun x : SchemeHomOver (𝟙 base) f => J.pts.symm (compPt x i)
  have hj (x : SchemeHomOver (𝟙 base) f) : J.pts (j x) = compPt x i :=
    J.pts.apply_symm_apply _
  apply lemma33 L hc hA d hF hg σ hne' j
  · intro x y he
    have e := congrArg J.pts he
    rw [hj, hj] at e
    exact Subtype.ext ((cancel_mono i.val).mp (congrArg Subtype.val e))
  · intro x y
    apply J.pts.injective
    rw [hj, J.add, hj, hj]
    exact hi _ _ _
  · intro x
    apply J.pts.injective
    apply Subtype.ext
    rw [← hact, hj]
    change (x.1 ≫ i.1) ≫ _ = x.1 ≫ i.1
    rw [Category.assoc, hfix]

#print axioms exists_jacobian
#print axioms Jacobian.induced_iff
#print axioms Jacobian.existsUnique_induced
#print axioms Jacobian.induced_spec
#print axioms lemma33_geometric

end
end Paper60.Fixed
