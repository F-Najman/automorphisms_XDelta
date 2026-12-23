import S3Reduced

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

/-! Two maps from a residue field into the double overlap are compared
using normality of the algebraic closure, including at nonclosed points. -/

variable {k : Type} [Field k] (κ : k →+* Qbar)
local notation "S" => Spec (CommRingCat.of k)
local notation "i" => Spec.map (CommRingCat.ofHom κ)

theorem specAut_inv (s : Gal) : specAut s⁻¹ ≫ specAut s = 𝟙 Ω := by
  rw [specAut, specAut, ← Spec.map_comp, ← Spec.map_id]
  exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext s.symm_apply_apply))

theorem specAut_inv' (s : Gal) : specAut s ≫ specAut s⁻¹ = 𝟙 Ω := by
  simpa only [inv_inv] using specAut_inv s⁻¹

theorem over_iff (s : Gal) : specAut s ≫ i = i ↔ ∀ x, s (κ x) = κ x := by
  rw [specAut, ← Spec.map_comp, Spec.map_injective.eq_iff]
  exact ⟨fun h x => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom h) x,
    fun h => CommRingCat.hom_ext (RingHom.ext h)⟩

theorem embeddings {L : Type} [Field L] (a b : Spec (CommRingCat.of L) ⟶ Ω)
    (h : a ≫ i = b ≫ i) : ∃ s : Gal, (∀ x, s (κ x) = κ x) ∧ a ≫ specAut s = b := by
  let f : Qbar →+* L := (Spec.preimage a).hom
  let g : Qbar →+* L := (Spec.preimage b).hom
  have : CharZero L := charZero_of_injective_ringHom f.injective
  obtain ⟨s,hs⟩ := AlgHom.exists_comp_eq_of_normal f.toRatAlgHom g.toRatAlgHom
  have e : a ≫ specAut s = b := by
    conv_lhs => lhs; rw [← Spec.map_preimage a]
    rw [specAut, ← Spec.map_comp]
    refine Eq.trans ?_ (Spec.map_preimage b)
    exact congrArg Spec.map (CommRingCat.hom_ext (RingHom.ext fun x => DFunLike.congr_fun hs x))
  refine ⟨s,(over_iff κ s).mp ?_, e⟩
  have : Epi a := by
    rw [← Spec.map_preimage a]
    infer_instance
  rw [← cancel_epi a, ← Category.assoc, e, h]

variable {X Y : Scheme.{0}} {p : Y ⟶ X} {r : Y ⟶ Ω} {q : X ⟶ Spec (CommRingCat.of k)}
    (H : IsPullback p r q (Spec.map (CommRingCat.ofHom κ)))

/-- The semilinear action, with the point of X held fixed. -/
def shift (s : Gal) (hs : ∀ x, s (κ x) = κ x) : Y ⟶ Y :=
  H.lift p (r ≫ specAut s) (by rw [Category.assoc, (over_iff κ s).mpr hs, H.w])

theorem shift_fst (s : Gal) (hs : ∀ x, s (κ x) = κ x) : shift κ H s hs ≫ p = p :=
  H.lift_fst _ _ _

theorem shift_snd (s : Gal) (hs : ∀ x, s (κ x) = κ x) : shift κ H s hs ≫ r = r ≫ specAut s :=
  H.lift_snd _ _ _

include H in
theorem comparable {L : Type} [Field L] (a b : Spec (CommRingCat.of L) ⟶ Y)
    (h : a ≫ p = b ≫ p) : ∃ (s : Gal) (hs : ∀ x, s (κ x) = κ x), a ≫ shift κ H s hs = b := by
  obtain ⟨s,hs,e⟩ := embeddings κ (a ≫ r) (b ≫ r)
    (by rw [Category.assoc, Category.assoc, ← H.w, ← Category.assoc, ← Category.assoc, h])
  refine ⟨s,hs,H.hom_ext ?_ ?_⟩
  · rw [Category.assoc,shift_fst,h]
  · rw [Category.assoc,shift_snd,← Category.assoc,e]

#print axioms comparable
end Paper60.SectionThree.Descent
end
