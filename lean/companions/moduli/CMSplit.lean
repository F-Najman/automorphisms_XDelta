import CMPicModel
import Theorems.Thm_AlgebraicCurve_Divisor_pullbackAlong_pushforwardAlong_eq_sum_of_decomposition
import Theorems.Thm_AlgebraicCurve_Divisor_pullbackAlong_algEquiv_eq_ofAlgAut_smul
import Theorems.Thm_AlgebraicCurve_Divisor_pushforwardAlong_pushforwardAlong
import Theorems.Thm_AlgebraicCurve_Divisor_pushforwardAlong_single_one_of_isAlgClosed
import Theorems.Thm_AlgebraicCurve_Place_exists_restrictAlong_eq_of_finiteDimensional_fieldRange
import Theorems.Thm_AlgebraicCurve_finrankAlong_id
import Theorems.Thm_AlgebraicCurve_finiteAlong_of_isIntegral
import Theorems.Thm_AlgebraicCurve_CurveModel_nonempty_of_perfectField
import Theorems.Thm_AlgebraicCurve_nonempty_place_of_transcendental_of_finiteDimensional
import Theorems.Thm_AlgebraicCurve_isCurveOver_iff_exists_transcendental_finiteDimensional
import Theorems.Thm_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental
import Theorems.Thm_ModularCurve_isCurveOver_and_essFiniteType_laurentBaseChange_xHFunctionField

set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 320000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.CMComparison

open Paper60.OggPort Paper60.SectionSeven AlgebraicCurve ModularCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GoodReductionJacobian NeronModelInfra
open AlgebraicGeometry.RelPicard
open scoped Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "base" => Spec (CommRingCat.of Qbar)
local notation "compPt" => NeronModelInfra.schemeHomOverComp

open scoped TensorProduct
variable {F E Z : Type} [Field F] [Algebra Qbar F] [Field E] [Algebra Qbar E]
    [Field Z] [Algebra Qbar Z]

/-! Work over a single finite splitting field. Separating the embeddings of
the cover turns the pull-push into an unweighted sum of pushforwards. -/
namespace Cover

def FunctionField (F : Type) [Field F] [Algebra Qbar F] :=
  ∃ x : F, Transcendental Qbar x ∧ FiniteDimensional (IntermediateField.adjoin Qbar {x}) F

/-- Transport a transcendence generator across a finite extension.
Adapted from the finite-extension calculation in FLT's XH Picard comparison. -/
theorem FunctionField.along (h : FunctionField F) (φ : F →ₐ[Qbar] E)
    (hf : FiniteAlong Qbar φ) : FunctionField E := by
  obtain ⟨x, ht, hd⟩ := h
  refine ⟨φ x, fun a => ht ((isAlgebraic_algHom_iff φ φ.injective).mp a), ?_⟩
  let := algebraAlong φ
  have := isScalarTower_along φ
  have : Module.Finite F E := hf
  let K := IntermediateField.adjoin Qbar ({x} : Set F)
  have : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have : Module.Finite K F := hd
  have : Module.Finite K E := Module.Finite.trans F E
  have hm : K.map φ = IntermediateField.adjoin Qbar {φ x} := by
    rw [show K = IntermediateField.adjoin Qbar {x} from rfl, IntermediateField.adjoin_map, Set.image_singleton]
  let e := ((K.equivMap φ).trans (IntermediateField.equivOfEq hm)).toRingEquiv
  refine Module.Finite.of_equiv_equiv e (RingEquiv.refl E) ?_
  ext
  rfl

theorem FunctionField.curve (h : FunctionField F) : IsCurveOver Qbar F := by
  obtain ⟨x, ht, hd⟩ := h
  exact isCurveOver_of_isAlgClosed_of_transcendental x ht

theorem FunctionField.model (h : FunctionField F) : Nonempty (PicModel F) := by
  let := h.curve
  obtain ⟨C⟩ := CurveModel.nonempty_of_perfectField Qbar F h
  obtain ⟨x, ht, hd⟩ := h
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  obtain ⟨p⟩ := nonempty_place_of_transcendental_of_finiteDimensional Qbar x ht hd
  exact PicModel.exists_on C (C.pointEquivPlace.symm p)

theorem integral {φ : F →ₐ[Qbar] E} (h : FiniteAlong Qbar φ) :
    φ.toRingHom.IsIntegral := by
  let := algebraAlong φ
  have : Module.Finite F E := h
  exact Algebra.IsIntegral.isIntegral (R := F)

theorem fieldRange {φ : F →ₐ[Qbar] E} (h : FiniteAlong Qbar φ) :
    FiniteDimensional φ.fieldRange E := by
  let := algebraAlong φ
  have : Module.Finite F E := h
  exact Module.Finite.of_equiv_equiv (AlgEquiv.ofInjectiveField φ).toRingEquiv
    (RingEquiv.refl E) (by ext; rfl)

theorem push_surjective [IsCurveOver Qbar F] (φ : F →ₐ[Qbar] E)
    (hi : φ.toRingHom.IsIntegral) (hf : FiniteAlong Qbar φ) :
    Function.Surjective (PicModel.push φ hi) := by
  have : CharZero E := charZero_of_injective_algebraMap (algebraMap Qbar E).injective
  have := fieldRange hf
  have hh (d : Divisor Qbar F) : ∃ t, Divisor.pushforwardAlong φ hi t = d := by
    induction d using Finsupp.induction_linear with
    | zero => exact ⟨0,map_zero _⟩
    | add d₁ d₂ h₁ h₂ =>
      obtain ⟨t, rfl⟩ := h₁
      obtain ⟨s, rfl⟩ := h₂
      exact ⟨_, map_add _ t s⟩
    | single v n =>
      obtain ⟨w, hw⟩ := Place.exists_restrictAlong_eq_of_finiteDimensional_fieldRange φ hi v
      refine ⟨n • Finsupp.single w 1, ?_⟩
      rw [map_zsmul, Divisor.pushforwardAlong_single_one_of_isAlgClosed φ hi hf, hw]
      ext v'
      by_cases h : v = v' <;> simp [h]
  intro d
  obtain ⟨t, ht⟩ := hh d
  have hd := d.property
  rw [Divisor.mem_degZero, ← ht, Divisor.degree_pushforwardAlong] at hd
  exact ⟨⟨t, Divisor.mem_degZero.mpr hd⟩, Subtype.ext ht⟩

theorem split (φ : F →ₐ[Qbar] E) (hf : FiniteAlong Qbar φ) :
    ∃ (Z : Type) (_ : Field Z) (_ : Algebra Qbar Z) (π : F →ₐ[Qbar] Z)
      (u : Fin (finrankAlong Qbar φ) → (E →ₐ[Qbar] Z)), FiniteAlong Qbar π ∧
        (∀ i, FiniteAlong Qbar (u i)) ∧ (∀ i, (u i).comp φ = π) ∧ Function.Injective u := by
  have : CharZero F := charZero_of_injective_algebraMap (algebraMap Qbar F).injective
  let := algebraAlong φ
  have := isScalarTower_along φ
  have : Module.Finite F E := hf
  let Z := ↥(IntermediateField.normalClosure F E (AlgebraicClosure F))
  let : Algebra Qbar Z := ((algebraMap F Z).comp (algebraMap Qbar F)).toAlgebra
  have : IsScalarTower Qbar F Z := IsScalarTower.of_algebraMap_eq fun _ => rfl
  let e : Fin (finrankAlong Qbar φ) ≃ (E →ₐ[F] Z) :=
    (Fintype.equivFinOfCardEq (AlgHom.card F E (AlgebraicClosure F))).symm.trans
      (normalClosure.algHomEquiv F E (AlgebraicClosure F)).symm
  let π := IsScalarTower.toAlgHom Qbar F Z
  let u := fun i => (e i).restrictScalars Qbar
  refine ⟨Z, _, _, π, u, ?_, ?_, ?_, (AlgHom.restrictScalars_injective Qbar).comp e.injective⟩
  · have eq : algebraAlong π = (inferInstance : Algebra F Z) :=
      Algebra.algebra_ext _ _ fun _ => rfl
    unfold FiniteAlong
    rw [eq]
    infer_instance
  · intro i
    let : Algebra E Z := algebraAlong (u i)
    have : IsScalarTower F E Z := IsScalarTower.of_algebraMap_eq fun x => ((e i).commutes x).symm
    exact Module.Finite.of_restrictScalars_finite F E Z
  · intro i
    apply AlgHom.ext
    exact (e i).commutes

theorem pull_id [HasPrincipalDivisors Qbar Z] (h : (AlgHom.id Qbar Z).toRingHom.IsIntegral)
    (d : Divisor Qbar Z) : Divisor.pullbackAlong (AlgHom.id Qbar Z) h d = d := by
  have hh := Divisor.pullbackAlong_algEquiv_eq_ofAlgAut_smul (1 : Z ≃ₐ[Qbar] Z) h d
  change _ = SemilinearAut.ofAlgAut (1 : Z ≃ₐ[Qbar] Z) • d at hh
  rw [map_one, one_smul] at hh
  exact hh

theorem pull_push [HasPrincipalDivisors Qbar E] [HasPrincipalDivisors Qbar Z]
    (φ : F →ₐ[Qbar] E) (π : F →ₐ[Qbar] Z)
    (hφ : φ.toRingHom.IsIntegral) (hπ : π.toRingHom.IsIntegral)
    (hf : FiniteAlong Qbar φ) (hp : FiniteAlong Qbar π)
    (u : Fin (finrankAlong Qbar φ) → (E →ₐ[Qbar] Z)) (hu : ∀ i, FiniteAlong Qbar (u i))
    (hs : ∀ i, (u i).comp φ = π) (hi : Function.Injective u) (d : Divisor Qbar Z) :
    Divisor.pullbackAlong φ hφ (Divisor.pushforwardAlong π hπ d) =
      ∑ i, Divisor.pushforwardAlong (u i) (integral (hu i)) d := by
  have hid : FiniteAlong Qbar (AlgHom.id Qbar Z) := by
    have eq : algebraAlong (AlgHom.id Qbar Z) = Algebra.id Z := by ext x : 1; rfl
    unfold FiniteAlong
    rw [eq]
    infer_instance
  have sep (i j) (hne : i ≠ j) : ∃ t : E ⊗[Qbar] Z,
      Algebra.TensorProduct.productMap (u i) (AlgHom.id Qbar Z) t = 0 ∧
        Algebra.TensorProduct.productMap (u j) (AlgHom.id Qbar Z) t ≠ 0 := by
    obtain ⟨x, hx⟩ : ∃ x, u j x ≠ u i x := by
      by_contra! h
      exact hne (hi (AlgHom.ext (fun x => (h x).symm)))
    refine ⟨x ⊗ₜ[Qbar] (1 : Z) - (1 : E) ⊗ₜ[Qbar] u i x, ?_⟩
    simp [Algebra.TensorProduct.productMap_apply_tmul, sub_ne_zero.mpr hx]
  have h := Divisor.pullbackAlong_pushforwardAlong_eq_sum_of_decomposition φ π hφ hπ hf hp _
    (fun _ => Z) u (fun _ => AlgHom.id Qbar Z) hs (fun i => integral (hu i))
    (fun _ => integral hid) hu (fun _ => hid)
    (by intro i; simp)
    (by simp [finrankAlong_id]) sep d
  simpa only [pull_id] using h

end Cover
#print axioms Cover.split
#print axioms Cover.pull_push

end
end Paper60.CMComparison
