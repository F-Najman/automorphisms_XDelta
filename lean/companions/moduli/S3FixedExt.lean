import Theorems.Thm_AlgebraicCurve_CurveModel_exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace

/-! # Geometric points detect automorphisms of a curve model

An algebraic automorphism detected on places is nonidentity whenever
the given automorphism of the scheme is nonidentity. -/

set_option autoImplicit false
set_option maxHeartbeats 850000

namespace Paper60.Fixed
open AlgebraicCurve CategoryTheory AlgebraicGeometry

noncomputable section

variable {K : Type} [Field K] [IsAlgClosed K]
local notation "base" => Spec (CommRingCat.of K)

/-- Any two morphisms over an algebraically closed field with reduced source
and separated target are equal if they agree on all geometric points. -/
theorem hom_ext {X Y : Scheme.{0}} {p : X ⟶ Spec (CommRingCat.of K)}
    {q : Y ⟶ Spec (CommRingCat.of K)} [IsReduced X] [LocallyOfFiniteType p]
    [LocallyOfFiniteType q] [IsSeparated q] {a b : X ⟶ Y} (ha : a ≫ q = p)
    (hb : b ≫ q = p) (h : ∀ x : {x : base ⟶ X // x ≫ p = 𝟙 _}, x.1 ≫ a = x.1 ≫ b) :
    a = b := by
  have : LocallyOfFiniteType (a ≫ q) := ha.symm ▸ inferInstanceAs (LocallyOfFiniteType p)
  apply ext_of_apply_eq q Set.univ isOpen_univ.isLocallyClosed dense_univ _ (ha.trans hb.symm)
  intro x _ hx
  obtain ⟨z, hz⟩ := (pointEquivClosedPoint p).surjective ⟨x, hx⟩
  have hz' : z.1 (IsLocalRing.closedPoint K) = x := congrArg Subtype.val hz
  rw [← hz']
  exact congrArg (fun t : base ⟶ Y => t (IsLocalRing.closedPoint K)) (h z)

variable {F : Type} [Field F] [Algebra K F] (C : CurveModel K F)

/-- A scheme automorphism is determined by the action of its corresponding
field automorphism on places. The field automorphism acts covariantly. -/
theorem iso_ext (u v : C.C ≅ C.C) (hu : u.hom ≫ C.toBase = C.toBase)
    (hv : v.hom ≫ C.toBase = C.toBase)
    (h : ∀ x : {p : base ⟶ C.C // p ≫ C.toBase = 𝟙 _},
      C.pointEquivPlace ⟨x.1 ≫ u.hom, by rw [Category.assoc, hu]; exact x.2⟩ =
      C.pointEquivPlace ⟨x.1 ≫ v.hom, by rw [Category.assoc, hv]; exact x.2⟩) :
    u = v := by
  apply Iso.ext
  exact hom_ext hu hv (fun x => congrArg Subtype.val (C.pointEquivPlace.injective (h x)))

theorem algEquiv_ne_one (v : C.C ≅ C.C) (hv : v.hom ≫ C.toBase = C.toBase)
    (hne : v ≠ Iso.refl _) (σ : F ≃ₐ[K] F)
    (h : ∀ x : {p : base ⟶ C.C // p ≫ C.toBase = 𝟙 _},
      C.pointEquivPlace ⟨x.1 ≫ v.hom, by rw [Category.assoc, hv]; exact x.2⟩ =
        SemilinearAut.ofAlgAut σ • C.pointEquivPlace x) :
    σ ≠ 1 := by
  intro he
  apply hne
  apply iso_ext C v (Iso.refl _) hv (Category.id_comp _)
  intro x
  rw [h, he, map_one, one_smul]
  exact congrArg C.pointEquivPlace (Subtype.ext (Category.comp_id _).symm)

theorem exists_algEquiv_ne_one (v : C.C ≅ C.C) (hv : v.hom ≫ C.toBase = C.toBase)
    (hne : v ≠ Iso.refl _) :
    ∃ σ : F ≃ₐ[K] F, σ ≠ 1 ∧ ∀ x : {p : base ⟶ C.C // p ≫ C.toBase = 𝟙 _},
      C.pointEquivPlace ⟨x.1 ≫ v.hom, by rw [Category.assoc, hv]; exact x.2⟩ =
        SemilinearAut.ofAlgAut σ • C.pointEquivPlace x := by
  obtain ⟨σ, h⟩ :=
    CurveModel.exists_algEquiv_pointEquivPlace_comp_hom_eq_ofAlgAut_smul_pointEquivPlace
      K F C C v hv
  exact ⟨σ, algEquiv_ne_one C v hv hne σ h, h⟩

#print axioms hom_ext
#print axioms iso_ext
#print axioms algEquiv_ne_one
#print axioms exists_algEquiv_ne_one

end
end Paper60.Fixed
