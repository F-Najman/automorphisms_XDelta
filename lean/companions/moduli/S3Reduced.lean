import S3Curve
import Theorems.Thm_Algebra_TensorProduct_isReduced_of_perfectField_of_isReduced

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

/-! Base change from a perfect field preserves reducedness even without
a finite type hypothesis. This is used on the double overlap of a possibly
infinite algebraic extension. -/

theorem reduced_tensor (k A L : Type) [Field k] [PerfectField k] [CommRing A] [Algebra k A]
    [_root_.IsReduced A] [Field L] [Algebra k L] : _root_.IsReduced (L ⊗[k] A) := by
  apply _root_.IsReduced.tensorProduct_of_flat_of_forall_fg
  intro B hB
  have : Algebra.FiniteType k B := B.fg_iff_finiteType.mp hB
  have : _root_.IsReduced B := isReduced_of_injective B.val Subtype.val_injective
  exact Algebra.TensorProduct.isReduced_of_perfectField_of_isReduced k B L

open P2MW.S_AlgebraicGeometry_exists_algEquiv_tensorProduct_functionField_pullback_of_isAlgebraic.AlgebraicGeometry
open TopologicalSpace

theorem reduced_pullback {k : Type} [Field k] [PerfectField k] (L : Type) [Field L] [Algebra k L]
    {X : Scheme.{0}} [AlgebraicGeometry.IsReduced X] (q : X ⟶ Spec (CommRingCat.of k)) :
    AlgebraicGeometry.IsReduced (pullback q (Spec.map (CommRingCat.ofHom (algebraMap k L)))) := by
  let i := Spec.map (CommRingCat.ofHom (algebraMap k L))
  let Y := pullback q i
  let p : Y ⟶ X := pullback.fst q i
  have : IsAffineHom p := Scheme.TwoAffineOpenCover.isAffineHom_fst q L
  choose U hu hm using fun y : Y =>
    exists_isAffineOpen_mem_and_subset (show p y ∈ (⊤ : X.Opens) from trivial)
  let V : Y → Y.Opens := fun y => p ⁻¹ᵁ U y
  have mem (y : Y) : y ∈ V y := p.mem_preimage.mpr (hm y).1
  have cv : IsOpenCover V := by
    apply IsOpenCover.mk
    apply top_unique
    exact fun y _ => (le_iSup V y) (mem y)
  refine @AlgebraicGeometry.IsReduced.of_openCover Y (Y.openCoverOfIsOpenCover V cv) ?_
  intro y
  have : Nonempty (U y).toScheme := ⟨⟨p y,(hm y).1⟩⟩
  let := Scheme.TwoAffineOpenCover.algebraOfHom q (U y)
  let := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd q i) (V y)
  have := reduced_tensor k Γ(X,U y) L
  obtain ⟨e,-⟩ := exists_algEquiv_tensorProduct_sections_preimage L q (U y) (hu y)
  have : _root_.IsReduced Γ(Y,V y) := isReduced_of_injective e.symm e.symm.injective
  have hv : IsAffineOpen (V y) := (hu y).preimage p
  exact isReduced_of_isOpenImmersion hv.isoSpec.hom

theorem reduced_overlap {k : Type} [Field k] [PerfectField k]
    {L : Type} [Field L] [Algebra k L] {X Y : Scheme.{0}} [AlgebraicGeometry.IsReduced Y]
    {q : X ⟶ Spec (CommRingCat.of k)} {p : Y ⟶ X} {r : Y ⟶ Spec (CommRingCat.of L)}
    (h : IsPullback p r q (Spec.map (CommRingCat.ofHom (algebraMap k L)))) :
    AlgebraicGeometry.IsReduced (pullback p p) := by
  have := reduced_pullback L (p ≫ q)
  have H := (IsPullback.of_hasPullback p p).paste_vert h
  exact isReduced_of_isOpenImmersion H.isoPullback.hom

#print axioms reduced_overlap
end Paper60.SectionThree.Descent
end
