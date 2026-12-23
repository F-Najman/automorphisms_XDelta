import MFGeneric

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false
noncomputable section

namespace Paper60.Forget

open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.SectionThree
open Paper60.Descent Paper60.OggPort Paper60.OggHecke Paper60.SectionSeven
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NeronModelInfra
open scoped MatrixGroups Classical


/-- The arrow on the given function fields, including across different constant fields. -/
def Induces {k k' L E : Type} [Field k] [Field k'] [Field L] [Field E] [Algebra k L] [Algebra k' E]
    (X : CurveModel k L) (Y : CurveModel k' E) (f : X.C ⟶ Y.C) (φ : E →+* L) : Prop :=
  X.C.fromSpecStalk (genericPoint X.C) ≫ f =
    Spec.map (CommRingCat.ofHom (X.ffEquiv.toRingHom.comp
       (φ.comp Y.ffEquiv.symm.toRingHom))) ≫ Y.C.fromSpecStalk (genericPoint Y.C)

namespace Induces

variable {k k' k'' L E D : Type} [Field k] [Field k'] [Field k'']
    [Field L] [Field E] [Field D] [Algebra k L] [Algebra k' E] [Algebra k'' D]
    {X : CurveModel k L} {Y : CurveModel k' E} {Z : CurveModel k'' D}
    {f f' : X.C ⟶ Y.C} {φ φ' : E →+* L}

theorem comp {g : Y.C ⟶ Z.C} {ψ : D →+* E} (hf : Induces X Y f φ) (hg : Induces Y Z g ψ) :
    Induces X Z (f ≫ g) (φ.comp ψ) := by
  unfold Induces at *
  rw [← Category.assoc, hf, Category.assoc, hg, ← Category.assoc, ← Spec.map_comp]
  congr 2
  ext t
  change X.ffEquiv (φ (Y.ffEquiv.symm (Y.ffEquiv (ψ (Z.ffEquiv.symm t))))) = _
  rw [Y.ffEquiv.symm_apply_apply]
  rfl

theorem unique (hf : Induces X Y f φ) (hg : Induces X Y f' φ) : f = f' := by
  have := separated Y.toBase
  exact generic_ext (hf.trans hg.symm)

theorem faithful (hf : Induces X Y f φ) (hg : Induces X Y f φ') : φ = φ' := by
  unfold Induces at *
  have he := Spec.map_injective ((cancel_mono _).mp (hf.symm.trans hg))
  refine RingHom.ext fun t => ?_
  have e := DFunLike.congr_fun (congrArg CommRingCat.Hom.hom he) (Y.ffEquiv t)
  change X.ffEquiv (φ (Y.ffEquiv.symm (Y.ffEquiv t))) =
    X.ffEquiv (φ' (Y.ffEquiv.symm (Y.ffEquiv t))) at e
  rw [Y.ffEquiv.symm_apply_apply] at e
  exact X.ffEquiv.injective e

theorem iff_eq (hf : Induces X Y f φ) (hg : Induces X Y f' φ') : f = f' ↔ φ = φ' := by
  constructor
  · rintro rfl
    exact faithful hf hg
  · rintro rfl
    exact unique hf hg

theorem id (X : CurveModel k L) : Induces X X (𝟙 _) (RingHom.id _) := by
  unfold Induces
  have he : CommRingCat.ofHom (X.ffEquiv.toRingHom.comp
      ((RingHom.id L).comp X.ffEquiv.symm.toRingHom)) = 𝟙 _ := by
    ext x
    exact X.ffEquiv.apply_symm_apply x
  rw [he, Spec.map_id, Category.id_comp, Category.comp_id]

end Induces

/-- A finite flat model of a function field embedding. -/
structure Realization {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    (X : CurveModel k L) (Y : CurveModel k E) (φ : E →ₐ[k] L) (hi : φ.toRingHom.IsIntegral) where
  map : X.C ⟶ Y.C
  overBase : map ≫ Y.toBase = X.toBase
  finite : IsFinite map
  flat : Flat map
  fp : LocallyOfFinitePresentation map
  rank : ∀ y : Y.C, map.finrank y = finrankAlong k φ
  generic : Induces X Y map φ.toRingHom
  closed : ∀ x : closedPoints X.C, ∃ h : map x.val ∈ closedPoints Y.C,
    Y.placeOfPoint ⟨map x.val, h⟩ = (X.placeOfPoint x).restrictAlong φ hi

theorem realization {k L E : Type} [Field k] [Field L] [Field E] [Algebra k L] [Algebra k E]
    (X : CurveModel k L) (Y : CurveModel k E) (φ : E →ₐ[k] L) (hi : φ.toRingHom.IsIntegral)
    (hf : FiniteAlong k φ) : Nonempty (Realization X Y φ hi) := by
  obtain ⟨π,h,fi,fl,fp,r,g,c,-⟩ := Y.exists_finite_flat_hom_of_algHom X φ hi hf
  exact ⟨⟨π,h,fi,fl,fp,r,g,c⟩⟩

end Paper60.Forget
