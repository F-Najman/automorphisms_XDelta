import CMFourierModel
import CMIsogeny
import CMComplement

/-! The geometric CM comparison for the Fourier Jacobian over the algebraic closure. -/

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

open Paper60.OggHecke

theorem PicModel.geometric_cm {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    (I : PicModel ↥(xHFunctionFieldBar N Δ)) (hI : OpenAction I.fourier) (A : CMOperator Δ) :
    ∃ (C : Factor I.fourier A.op) (D : Factor I.fourier (complement A.scale A.op)),
      LinearMap.range (DiamondCompare.eval N Δ A.polynomial) = cmSubspaceDelta N Δ ∧
      LinearMap.range (DiamondCompare.eval N Δ A.otherPolynomial) = nonCMSubspace Δ ∧
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      SmoothOfRelativeDimension (Module.finrank ℂ (nonCMSubspace Δ)) D.b ∧
      Nonempty (RealizesCM Δ C.law) ∧
      Respects (C.law.prod D.law) I.law (C.addition D) ∧
      IsFinite (C.addition D).val ∧ Flat (C.addition D).val ∧ Surjective (C.addition D).val ∧
      C.NoMaps D ∧ D.NoMaps C := by
  obtain ⟨hA, k⟩ := I.fourier.both_algebraic I.all_generators A
  obtain ⟨C⟩ := hA.factor
  obtain ⟨D⟩ := k.factor
  obtain ⟨hfin, hflat, hsurj⟩ := Factor.addition_isogeny (A := A) C D
  exact ⟨C, D, A.classical_image, A.other_classical_image,
    C.dimension A.image_eq, D.other_dimension (A := A), ⟨C.realization A.image_eq⟩,
    C.addition_hom D, hfin, hflat, hsurj, no_cross_hom hI A C D⟩

/-- Paper 60, §2, for every intermediate Fourier curve. Both complementary
operators act on one marked Picard scheme. Their scheme images have the
dimensions of the two indicated subspaces of cusp forms. -/
theorem geometric_cm_comparison (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    ∃ (I : PicModel ↥(xHFunctionFieldBar N Δ)) (A : CMOperator Δ)
      (C : Factor I.fourier A.op) (D : Factor I.fourier (complement A.scale A.op)),
      OpenAction I.fourier ∧
      I.fourier.HasGenerators ∧
      LinearMap.range (DiamondCompare.eval N Δ A.polynomial) = cmSubspaceDelta N Δ ∧
      LinearMap.range (DiamondCompare.eval N Δ A.otherPolynomial) = nonCMSubspace Δ ∧
      SmoothOfRelativeDimension (Module.finrank ℂ (cmSubspaceDelta N Δ)) C.b ∧
      SmoothOfRelativeDimension (Module.finrank ℂ (nonCMSubspace Δ)) D.b ∧
      Nonempty (RealizesCM Δ C.law) ∧
      Respects (C.law.prod D.law) I.law (C.addition D) ∧
      IsFinite (C.addition D).val ∧ Flat (C.addition D).val ∧ Surjective (C.addition D).val ∧
      C.NoMaps D ∧ D.NoMaps C := by
  obtain ⟨I, hI⟩ := exists_fourier_model N Δ
  obtain ⟨A⟩ := exists_cm_operator Δ
  obtain ⟨C, D, h⟩ := I.geometric_cm hI A
  exact ⟨I, A, C, D, hI, I.all_generators, h⟩

#print axioms PicModel.geometric_cm
#print axioms geometric_cm_comparison

end
end Paper60.CMComparison
