import Definitions.Def_AlgebraicCurve_Correspondence
import Theorems.Thm_AlgebraicCurve_isClosed_singleton_of_ne_genericPoint
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-!
For finite flat maps of smooth proper curves in characteristic zero, place
ramification indices equal to one imply scheme-theoretic étaleness.
-/

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry

namespace AlgebraicCurve.CurveModel

open Topology

noncomputable section

universe u v w

/- The generic-point comparison is adapted from the FLT proof of
   CurveModel.ramificationIndexAlong_pointEquivPlace_eq_one_of_formallyUnramified. -/
section FieldMap

variable {X Y : Scheme.{u}} [IsIntegral X] [IsIntegral Y]

private theorem apply_genericPoint_eq (f : X ⟶ Y) [Flat f] :
    f.base (genericPoint X) = genericPoint Y := by
  obtain ⟨a, ha, hfa⟩ := Flat.generalizingMap f (genericPoint_specializes (f.base (genericPoint X)))
  have hgen : IsGenericPoint a (Set.univ : Set X) := by
    rw [isGenericPoint_iff_specializes]
    intro y
    simp only [Set.mem_univ, iff_true]
    exact ha.trans (genericPoint_specializes y)
  have : a = genericPoint X := hgen.eq (genericPoint_spec X)
  rw [← this]
  exact hfa

private def fieldMap (f : X ⟶ Y) (h : f.base (genericPoint X) = genericPoint Y) :
    Y.functionField →+* X.functionField :=
  (f.stalkMap (genericPoint X)).hom.comp
    (Y.presheaf.stalkSpecializes (specializes_of_eq h : f.base (genericPoint X) ⤳ genericPoint Y)).hom

private theorem fieldMap_eq (f : X ⟶ Y) (h : f.base (genericPoint X) = genericPoint Y) :
    CommRingCat.ofHom (fieldMap f h) =
      Y.presheaf.stalkSpecializes (specializes_of_eq h : f.base (genericPoint X) ⤳ genericPoint Y) ≫
        f.stalkMap (genericPoint X) := rfl

private theorem algebraMap_stalkMap (f : X ⟶ Y) (h : f.base (genericPoint X) = genericPoint Y)
    (p : X) (s : Y.presheaf.stalk (f.base p)) :
    algebraMap _ X.functionField (f.stalkMap p s) = fieldMap f h (algebraMap _ Y.functionField s) := by
  change (X.presheaf.stalkSpecializes (genericPoint_specializes p)).hom (f.stalkMap p s) =
    (f.stalkMap (genericPoint X)).hom ((Y.presheaf.stalkSpecializes _).hom
      ((Y.presheaf.stalkSpecializes (genericPoint_specializes (f.base p))).hom s))
  rw [← Scheme.Hom.stalkSpecializes_stalkMap_apply f (genericPoint X) p (genericPoint_specializes p) s]
  congr 1
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.stalkSpecializes_comp]

private theorem fieldMap_eq_of_fromSpecStalk_comp_eq (f : X ⟶ Y)
    (h : f.base (genericPoint X) = genericPoint Y) (c : Y.functionField →+* X.functionField)
    (hc : X.fromSpecStalk (genericPoint X) ≫ f =
      Spec.map (CommRingCat.ofHom c) ≫ Y.fromSpecStalk (genericPoint Y)) :
    fieldMap f h = c := by
  have key : Spec.map (CommRingCat.ofHom (fieldMap f h)) ≫ Y.fromSpecStalk (genericPoint Y) =
      Spec.map (CommRingCat.ofHom c) ≫ Y.fromSpecStalk (genericPoint Y) := by
    rw [← hc, fieldMap_eq, Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
      Scheme.SpecMap_stalkMap_fromSpecStalk]
  have := (cancel_mono (Y.fromSpecStalk (genericPoint Y))).mp key
  have := Spec.map_injective this
  exact congrArg CommRingCat.Hom.hom this

end FieldMap

private theorem map_maximalIdeal_ringEquiv
    {A B : Type*} [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    (e : A ≃+* B) :
    (IsLocalRing.maximalIdeal A).map e.toRingHom = IsLocalRing.maximalIdeal B :=
  IsLocalRing.eq_maximalIdeal
    ((Ideal.isMaximal_map_iff_of_bijective e.toRingHom e.bijective).mpr inferInstance)

private def stalkEquivValuationSubring {K : Type u} [Field K]
    {L : Type v} [Field L] [Algebra K L] (M : CurveModel K L) (x : closedPoints M.C) :
    M.C.presheaf.stalk x.1 ≃+* (M.placeOfPoint x).toValuationSubring := by
  let R := M.C.presheaf.stalk x.1
  let ρ := M.ffEquiv.symm.toRingHom.comp (algebraMap R M.C.functionField)
  let g : R →+* (M.placeOfPoint x).toValuationSubring :=
    ρ.codRestrict _ (fun s => by
      rw [← ValuationSubring.mem_toSubring, ← M.range_stalk_eq x]
      exact ⟨s, rfl⟩)
  refine RingEquiv.ofBijective g ⟨?_, ?_⟩
  · intro r s h
    exact IsFractionRing.injective R M.C.functionField
      (M.ffEquiv.symm.injective (congrArg Subtype.val h))
  · intro a
    have ha : (a : L) ∈ ρ.range := by
      rw [M.range_stalk_eq x]
      exact a.2
    obtain ⟨s, hs⟩ := ha
    exact ⟨s, Subtype.ext hs⟩

private theorem irreducible_of_ord_eq_one {K : Type u} [Field K]
    {L : Type v} [Field L] [Algebra K L] (P : Place K L) {a : P.toValuationSubring}
    (h : P.ord (a : L) = 1) : Irreducible a := by
  have ha : (a : L) ≠ 0 := by
    intro hz
    rw [hz, Place.ord_zero] at h
    exact zero_ne_one h
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible P.toValuationSubring
  obtain ⟨z, hz⟩ := P.exists_unit_mul_zpow ha ht
  have heq : a = (z : P.toValuationSubring) * t := by
    apply Subtype.ext
    simpa [h] using hz
  rw [heq]
  exact (irreducible_units_mul z).mpr ht

private theorem formallyUnramified_stalkMap_of_map_maximalIdeal
    {K : Type u} [Field K] [CharZero K]
    {X Y : Scheme.{u}} (p : Y ⟶ Spec (CommRingCat.of K))
    (f : X ⟶ Y) [LocallyQuasiFinite f] [LocallyOfFiniteType f] (x : X)
    (hmax : (IsLocalRing.maximalIdeal (Y.presheaf.stalk (f x))).map (f.stalkMap x).hom =
      IsLocalRing.maximalIdeal (X.presheaf.stalk x)) :
    (f.stalkMap x).hom.FormallyUnramified := by
  let R := Y.presheaf.stalk (f x)
  let S := X.presheaf.stalk x
  let : Algebra R S := (f.stalkMap x).hom.toAlgebra
  have : IsLocalHom (algebraMap R S) := inferInstanceAs (IsLocalHom (f.stalkMap x).hom)
  have : Algebra.EssFiniteType R S := LocallyOfFiniteType.stalkMap f x
  have : Algebra.QuasiFinite R S := f.quasiFiniteAt x
  let ρ : K →+* IsLocalRing.ResidueField R :=
    (IsLocalRing.residue R).comp <|
      (Y.presheaf.germ ⊤ (f x) trivial).hom.comp <|
        p.appTop.hom.comp (Scheme.ΓSpecIso (CommRingCat.of K)).inv.hom
  have : CharZero (IsLocalRing.ResidueField R) := charZero_of_injective_ringHom ρ.injective
  have : Algebra.QuasiFinite R (IsLocalRing.ResidueField S) :=
    Algebra.QuasiFinite.trans R S _
  have : Algebra.QuasiFinite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
    Algebra.QuasiFinite.of_restrictScalars R _ _
  have : Module.Finite (IsLocalRing.ResidueField R) (IsLocalRing.ResidueField S) :=
    Module.Finite.of_quasiFinite
  exact Algebra.FormallyUnramified.of_map_maximalIdeal hmax

private theorem map_maximalIdeal_stalkMap_of_ramificationIndex_eq_one
    {K : Type u} [Field K] {F : Type v} [Field F] [Algebra K F]
    {L : Type w} [Field L] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K L)
    (φ : F →ₐ[K] L) (hφ : φ.toRingHom.IsIntegral)
    (f : N.C ⟶ M.C)
    (hη : f.base (genericPoint N.C) = genericPoint M.C)
    (hgen : N.C.fromSpecStalk (genericPoint N.C) ≫ f =
      Spec.map (CommRingCat.ofHom (N.ffEquiv.toRingHom.comp
        (φ.toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
          M.C.fromSpecStalk (genericPoint M.C))
    (x : closedPoints N.C) (hx : f x.1 ∈ closedPoints M.C)
    (hplace : M.placeOfPoint ⟨f x.1, hx⟩ = (N.placeOfPoint x).restrictAlong φ hφ)
    (he : (N.placeOfPoint x).ramificationIndexAlong φ = 1) :
    (IsLocalRing.maximalIdeal (M.C.presheaf.stalk (f x.1))).map (f.stalkMap x.1).hom =
      IsLocalRing.maximalIdeal (N.C.presheaf.stalk x.1) := by
  let P := N.placeOfPoint x
  let Q := M.placeOfPoint ⟨f x.1, hx⟩
  let R := M.C.presheaf.stalk (f x.1)
  let S := N.C.presheaf.stalk x.1
  let g : R →+* S := (f.stalkMap x.1).hom
  let eR : R ≃+* Q.toValuationSubring := stalkEquivValuationSubring M ⟨f x.1, hx⟩
  let eS : S ≃+* P.toValuationSubring := stalkEquivValuationSubring N x
  have hB := fieldMap_eq_of_fromSpecStalk_comp_eq f hη _ hgen
  have hcompat (r : R) : (eS (g r) : L) = φ (eR r : F) := by
    change N.ffEquiv.symm (algebraMap S N.C.functionField (g r)) =
      φ (M.ffEquiv.symm (algebraMap R M.C.functionField r))
    rw [algebraMap_stalkMap f hη x.1 r, hB]
    simp [R]
  obtain ⟨t, ht⟩ := IsDiscreteValuationRing.exists_irreducible Q.toValuationSubring
  let r := eR.symm t
  have hord : P.ord (eS (g r) : L) = 1 := by
    rw [hcompat, P.ord_restrictAlong φ hφ]
    change ((N.placeOfPoint x).ramificationIndexAlong φ : ℤ) *
      ((N.placeOfPoint x).restrictAlong φ hφ).ord (eR r : F) = 1
    rw [he, ← hplace]
    change (↑(1 : ℕ) : ℤ) * Q.ord (eR (eR.symm t) : F) = 1
    rw [eR.apply_symm_apply, Q.ord_coe_irreducible ht]
    norm_num
  have hg := (irreducible_of_ord_eq_one P hord).maximalIdeal_eq
  have hR := map_maximalIdeal_ringEquiv eR.symm
  rw [ht.maximalIdeal_eq, Ideal.map_span, Set.image_singleton] at hR
  have hS := map_maximalIdeal_ringEquiv eS.symm
  rw [hg, Ideal.map_span, Set.image_singleton] at hS
  change (IsLocalRing.maximalIdeal R).map g = IsLocalRing.maximalIdeal S
  rw [← hR, ← hS, Ideal.map_span, Set.image_singleton]
  simp [r]

/-- A finite flat map of curve models in characteristic zero is étale if all the
places of the source have ramification index one in the given extension. -/
theorem etale_of_ramificationIndexAlong_eq_one
    {K : Type u} [Field K] [CharZero K]
    {F : Type v} [Field F] [Algebra K F] {L : Type w} [Field L] [Algebra K L]
    (M : CurveModel K F) (N : CurveModel K L)
    (φ : F →ₐ[K] L) (hφ : φ.toRingHom.IsIntegral)
    (f : N.C ⟶ M.C) [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (hgen : N.C.fromSpecStalk (genericPoint N.C) ≫ f =
      Spec.map (CommRingCat.ofHom (N.ffEquiv.toRingHom.comp
        (φ.toRingHom.comp M.ffEquiv.symm.toRingHom))) ≫
          M.C.fromSpecStalk (genericPoint M.C))
    (hclosed : ∀ x : closedPoints N.C, ∃ h : f x.1 ∈ closedPoints M.C,
        M.placeOfPoint ⟨f x.1, h⟩ = (N.placeOfPoint x).restrictAlong φ hφ)
    (hram : ∀ P : Place K L, P.ramificationIndexAlong φ = 1) :
    Etale f := by
  refine Etale.iff_flat_and_formallyUnramified.mpr ⟨‹_›, ?_, ‹_›⟩
  refine HasRingHomProperty.of_stalkMap RingHom.FormallyUnramified.ofLocalizationPrime (fun x => ?_)
  apply formallyUnramified_stalkMap_of_map_maximalIdeal M.toBase f x
  have hη := apply_genericPoint_eq f
  by_cases hx : x = genericPoint N.C
  · subst x
    have hR : ∀ y : M.C, y = genericPoint M.C → IsField (M.C.presheaf.stalk y) := by
      rintro y rfl
      exact Field.toIsField M.C.functionField
    rw [(IsLocalRing.isField_iff_maximalIdeal_eq).mp (hR _ hη),
      (IsLocalRing.isField_iff_maximalIdeal_eq).mp (Field.toIsField N.C.functionField),
      Ideal.map_bot]
  · let z : closedPoints N.C := ⟨x, isClosed_singleton_of_ne_genericPoint N.toBase x hx⟩
    obtain ⟨hz, hplace⟩ := hclosed z
    exact map_maximalIdeal_stalkMap_of_ramificationIndex_eq_one M N φ hφ f hη hgen
      z hz hplace (hram (N.placeOfPoint z))

#print axioms etale_of_ramificationIndexAlong_eq_one

end

end AlgebraicCurve.CurveModel
