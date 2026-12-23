import MarkedTensor
import Theorems.Thm_AlgebraicGeometry_exists_algEquiv_tensorProduct_functionField_pullback_of_isAlgebraic
import Theorems.Thm_AlgebraicCurve_exists_curveModel_iso_of_algEquiv_functionField
import CheckGoodModels
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

open Paper60.Descent Paper60.OggPort ModularCurve AlgebraicCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct Classical

noncomputable section

namespace Paper60.Arithmetic

local notation "Qbar" => AlgebraicClosure ℚ

open P2MW.S_AlgebraicGeometry_exists_algEquiv_tensorProduct_functionField_pullback_of_isAlgebraic.AlgebraicGeometry
open TopologicalSpace

/-- The extension of constants used throughout. -/
abbrev base : Spec (CommRingCat.of Qbar) ⟶ Spec (CommRingCat.of ℚ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℚ Qbar))

section
variable {L : Type} [Field L] [Algebra ℚ L] (C : CurveModel ℚ L)

/-- Geometric integrality from the tensor product of constants with the function field.
Use affine neighbourhoods through a common point. -/
theorem integral_base [IsDomain (Qbar ⊗[ℚ] L)] :
    AlgebraicGeometry.IsIntegral (pullback C.toBase base) := by
  let Y := pullback C.toBase base
  let p : Y ⟶ C.C := pullback.fst C.toBase base
  have : IsAffineHom p := Scheme.TwoAffineOpenCover.isAffineHom_fst C.toBase Qbar
  let η := genericPoint C.C
  obtain ⟨y, hy⟩ := p.surjective η
  choose U hu hm using fun x : C.C => C.finset_subset_affineOpen {η,x}
  let V : C.C → Y.Opens := fun x => p ⁻¹ᵁ U x
  have hyV (x : C.C) : y ∈ V x := p.mem_preimage.mpr (hy.symm ▸ hm x η (by simp))
  have cv : IsOpenCover V := by
    apply IsOpenCover.mk
    apply top_unique
    intro z _
    exact (le_iSup V (p z)) (p.mem_preimage.mpr (hm (p z) (p z) (by simp)))
  have hint (x : C.C) : AlgebraicGeometry.IsIntegral (V x).toScheme := by
    have : Nonempty (U x).toScheme := ⟨⟨η, hm x η (by simp)⟩⟩
    have : Nonempty (V x).toScheme := ⟨⟨y, hyV x⟩⟩
    have hv : IsAffineOpen (V x) := (hu x).preimage p
    let := C.functionFieldAlgebra
    let := Scheme.TwoAffineOpenCover.algebraOfHom C.toBase (U x)
    let := Scheme.TwoAffineOpenCover.algebraOfHom (pullback.snd C.toBase base) (V x)
    have := isScalarTower_sections_functionField C.toBase (U x)
    have := functionField_isFractionRing_of_isAffineOpen C.C (U x) (hu x)
    let g : Γ(C.C, U x) →ₐ[ℚ] C.C.functionField :=
      IsScalarTower.toAlgHom ℚ Γ(C.C, U x) C.C.functionField
    have hg : Function.Injective g := IsFractionRing.injective _ _
    let a := Algebra.TensorProduct.map (AlgHom.id Qbar Qbar) g
    have ha : Function.Injective a := TensorProduct.map_injective_of_flat_flat
      (AlgHom.id ℚ Qbar).toLinearMap g.toLinearMap Function.injective_id hg
    have : IsDomain (Qbar ⊗[ℚ] C.C.functionField) :=
      MulEquiv.isDomain _ (Algebra.TensorProduct.congr
        (AlgEquiv.refl : Qbar ≃ₐ[Qbar] Qbar) C.ffAlgEquiv.symm).toMulEquiv
    have : IsDomain (Qbar ⊗[ℚ] Γ(C.C, U x)) := Function.Injective.isDomain a.toRingHom ha
    obtain ⟨e, -⟩ := exists_algEquiv_tensorProduct_sections_preimage Qbar C.toBase (U x) (hu x)
    have : IsDomain Γ(Y, V x) := MulEquiv.isDomain _ e.symm.toMulEquiv
    exact isIntegral_of_isOpenImmersion hv.isoSpec.hom
  have : AlgebraicGeometry.IsReduced Y := by
    refine @AlgebraicGeometry.IsReduced.of_openCover Y (Y.openCoverOfIsOpenCover V cv) ?_
    exact fun x => isReduced_of_isIntegral (V x).toScheme
  have : Nonempty Y := ⟨y⟩
  have : PreirreducibleSpace Y := by
    refine PreirreducibleSpace.of_isOpenCover ?_ cv fun x => ?_
    · intro a b _ h
      exact show y ∈ (⊥ : Y.Opens) from
        h.le_bot (show y ∈ V a ⊓ V b from ⟨hyV a, hyV b⟩)
    · exact (irreducibleSpace_of_isIntegral (V x).toScheme).toPreirreducibleSpace
  have : IrreducibleSpace Y := ⟨inferInstance⟩
  exact isIntegral_of_irreducibleSpace_of_isReduced Y

end

set_option quotPrecheck false
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)

local notation "Fb" => ↥(xHFunctionFieldBar N Δ)
local notation "K" => ↥(twistedInvariants N Δ κ)

open GoodReduction

/-- A rational curve with an explicit identification of its scalar extension.
On every nonempty open the map on functions is the actual inclusion of fixed elements. -/
structure RationalCurve where
  model : CurveModel ℚ K
  fibre : Fibre model.toBase base Fb
  pull : ∀ (U : model.C.Opens) [Nonempty U.toScheme]
    [Nonempty (((fibre.e ≫ pullback.fst model.toBase base) ⁻¹ᵁ U).toScheme)]
    (s : Γ(model.C, U)),
    fibre.model.ffEquiv.symm (fibre.model.C.germToFunctionField
      ((fibre.e ≫ pullback.fst model.toBase base) ⁻¹ᵁ U)
      ((fibre.e ≫ pullback.fst model.toBase base).app U s)) =
    (model.ffEquiv.symm (model.C.germToFunctionField U s)).val

theorem rationalCurve_nonempty : Nonempty (RationalCurve N Δ κ) := by
  obtain ⟨C⟩ := twisted_curve N Δ κ
  obtain ⟨-, T, ht⟩ := twisted_tensor N Δ κ
  have : IsDomain (Qbar ⊗[ℚ] K) := MulEquiv.isDomain _ T.toMulEquiv
  let Y := pullback C.toBase base
  let p := pullback.fst C.toBase base
  let q := pullback.snd C.toBase base
  have hY : AlgebraicGeometry.IsIntegral Y := integral_base C
  let := C.functionFieldAlgebra
  let := (baseToFunctionField q).toAlgebra
  obtain ⟨Φ, hΦ⟩ := exists_algEquiv_tensorProduct_functionField_pullback_of_isAlgebraic Qbar C.toBase
  let E := Algebra.TensorProduct.congr (AlgEquiv.refl : Qbar ≃ₐ[Qbar] Qbar) C.ffAlgEquiv
  let ι : Fb ≃ₐ[Qbar] Y.functionField := T.symm.trans (E.trans Φ)
  obtain ⟨B, e, he, hh⟩ := exists_curveModel_iso_of_algEquiv_functionField Qbar Y q Fb
    ι.toRingEquiv ι.commutes
  refine ⟨⟨C, ⟨B, e.hom, inferInstance, he⟩, ?_⟩⟩
  intro U hU hV s
  change Nonempty (e.hom ⁻¹ᵁ p ⁻¹ᵁ U).toScheme at hV
  have hp : Nonempty (p ⁻¹ᵁ U).toScheme := by
    obtain ⟨x⟩ := hV
    exact ⟨⟨e.hom x.val, x.property⟩⟩
  let t := C.C.germToFunctionField U s
  refine (hh (p ⁻¹ᵁ U) (p.app U s)).trans ?_
  rw [← hΦ U s, ← ht]
  change ι.symm (Φ (1 ⊗ₜ[ℚ] t)) = T (1 ⊗ₜ[ℚ] C.ffEquiv.symm t)
  apply ι.injective
  rw [ι.apply_symm_apply]
  change Φ _ = Φ (E (T.symm (T _)))
  rw [T.symm_apply_apply]
  change Φ _ = Φ (1 ⊗ₜ[ℚ] C.ffEquiv (C.ffEquiv.symm t))
  rw [C.ffEquiv.apply_symm_apply]

end Paper60.Arithmetic
