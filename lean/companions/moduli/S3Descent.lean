import S3Overlap

set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Classical
open Paper60.OggPort Paper60.Arithmetic

noncomputable section
namespace Paper60.SectionThree.Descent
local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)
local notation "Ω" => Spec (CommRingCat.of Qbar)
local notation "rat" => Spec (CommRingCat.of ℚ)

variable {k : Type} [Field k] (κ : k →+* Qbar)
local notation "S" => Spec (CommRingCat.of k)
local notation "i" => Spec.map (CommRingCat.ofHom κ)

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {r : Y ⟶ Ω} {q : X ⟶ Spec (CommRingCat.of k)}
    (H : IsPullback p r q (Spec.map (CommRingCat.ofHom κ)))


/-! Descent of morphisms from the algebraic closure using the effective
epimorphism associated to a faithfully flat quasi-compact map. -/

include H in
theorem effective : EffectiveEpi p := by
  let := κ.toAlgebra
  have : Flat i := by infer_instance
  have : Surjective i := by infer_instance
  have : QuasiCompact i := by infer_instance
  rw [← H.isoPullback_hom_fst]
  infer_instance

variable [PerfectField k] [AlgebraicGeometry.IsReduced Y] [IsSeparated q]

include H in
theorem desc_map (u : Y ⟶ Y) (hu : u ≫ r = r)
    (hs : ∀ (s : Gal) (h : ∀ x, s (κ x) = κ x), shift κ H s h ≫ u = u ≫ shift κ H s h) :
    ∃! v : X ⟶ X, p ≫ v = u ≫ p := by
  let := κ.toAlgebra
  have : AlgebraicGeometry.IsReduced (pullback p p) := reduced_overlap H
  have : EffectiveEpi p := effective κ H
  have h : pullback.fst p p ≫ u ≫ p = pullback.snd p p ≫ u ≫ p := by
    refine ext_of_fromSpecResidueField_eq _ _ q Set.univ dense_univ ?_ ?_
    · intro x _
      let t : Spec (CommRingCat.of ((pullback p p).residueField x)) ⟶ pullback p p := (pullback p p).fromSpecResidueField x
      obtain ⟨s,hk,e⟩ := comparable κ H (t ≫ pullback.fst p p) (t ≫ pullback.snd p p)
        (by rw [Category.assoc, Category.assoc, pullback.condition])
      change t ≫ _ = t ≫ _
      erw [← Category.assoc t, ← Category.assoc t, ← e]
      simp only [Category.assoc]
      rw [← Category.assoc (shift κ H s hk), hs, Category.assoc u, shift_fst]
    · simp only [Category.assoc, H.w, ← Category.assoc u r, hu]
      rw [← H.w, ← Category.assoc, ← Category.assoc, pullback.condition]
  have hh {Z : Scheme.{0}} (f g : Z ⟶ Y) (he : f ≫ p = g ≫ p) :
      f ≫ u ≫ p = g ≫ u ≫ p := by
    have e := congrArg (fun w => pullback.lift f g he ≫ w) h
    simpa only [pullback.lift_fst_assoc,pullback.lift_snd_assoc] using e
  exact ⟨EffectiveEpi.desc p (u ≫ p) hh, EffectiveEpi.fac p (u ≫ p) hh,
    fun v hv => (cancel_epi p).mp (hv.trans (EffectiveEpi.fac _ _ hh).symm)⟩

include H in
theorem desc_iso (u : Y ≅ Y) (hu : u.hom ≫ r = r)
    (hs : ∀ (s : Gal) (h : ∀ x, s (κ x) = κ x), shift κ H s h ≫ u.hom = u.hom ≫ shift κ H s h) :
    ∃! v : X ≅ X, v.hom ≫ q = q ∧ p ≫ v.hom = u.hom ≫ p := by
  have : EffectiveEpi p := effective κ H
  obtain ⟨v,hv,-⟩ := desc_map κ H u.hom hu hs
  obtain ⟨w,hw,-⟩ := desc_map κ H u.inv (by rw [Iso.inv_comp_eq,hu]) (by
    intro s h
    rw [Iso.comp_inv_eq,Category.assoc,hs,Iso.inv_hom_id_assoc])
  have e : v ≫ w = 𝟙 X := (cancel_epi p).mp (by
    rw [← Category.assoc, hv, Category.assoc, hw, Iso.hom_inv_id_assoc, Category.comp_id])
  have f : w ≫ v = 𝟙 X := (cancel_epi p).mp (by
    rw [← Category.assoc, hw, Category.assoc, hv, Iso.inv_hom_id_assoc, Category.comp_id])
  have hq : v ≫ q = q := (cancel_epi p).mp (by
    rw [← Category.assoc,hv,Category.assoc,H.w,← Category.assoc,hu])
  exact ⟨⟨v,w,e,f⟩, ⟨hq,hv⟩, fun z hz => Iso.ext ((cancel_epi p).mp (hz.2.trans hv.symm))⟩

#print axioms desc_iso
end Paper60.SectionThree.Descent
end
