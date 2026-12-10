import CheckAnalyticDiamond
import CheckAnalyticPicard37
import CheckHeckeTranspose

set_option autoImplicit false

namespace Paper60.OggPort

open AlgebraicCurve CongruenceSubgroup ModularCurve Paper60.Hecke Paper60.OggHecke
open Subgroup.CompactifiedQuotient TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
  Paper60.GonalityBridge
open scoped MatrixGroups Manifold UpperHalfPlane

noncomputable section

local notation "Γ₃₇" => gammaDelta 37 delta37
local notation "G₃₇" => Analytic.projectiveGroup Γ₃₇
local notation "X₃₇" => Subgroup.CompactifiedQuotient G₃₇
local notation "F₀" => xHFunctionField 37 delta37

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

local instance : CompactSpace X₃₇ :=
  (Γ₃₇).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Paper 60's compact analytic diamond represented by the matrix with lower-right entry 5. -/
def analyticDiamond37 : Analytic.Aut Γ₃₇ :=
  analyticDiamond 37 delta37 ⟨hecke37_diamondMatrix, hecke37_diamondMatrix_mem⟩

theorem analyticDiamond37_ofQuotient (z : ℍ) :
    analyticDiamond37 (ofQuotient (Quotient.mk'' z)) =
      ofQuotient (Quotient.mk'' (hecke37_diamondMatrix • z)) :=
  analyticDiamond_ofQuotient 37 delta37 ⟨hecke37_diamondMatrix, hecke37_diamondMatrix_mem⟩ z

theorem analyticDiamond37_symm_ofQuotient (z : ℍ) :
    analyticDiamond37.symm (ofQuotient (Quotient.mk'' z)) =
      ofQuotient (Quotient.mk'' (hecke37_diamondMatrix⁻¹ • z)) :=
  analyticDiamond_symm_ofQuotient 37 delta37 ⟨hecke37_diamondMatrix, hecke37_diamondMatrix_mem⟩ z

theorem analyticDiamond37_matches_arithmetic (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) (x₀ : X₃₇) :
    ∃ σ : laurentBaseChange ℂ F₀ ≃ₐ[ℂ] laurentBaseChange ℂ F₀,
      (∀ x : xHFunctionFieldBar 37 delta37,
        complexFourierEmbedding ι F₀ (diamondAutHBar 37 delta37
          (primeDiamond hecke37_good) x) =
          σ (complexFourierEmbedding ι F₀ x)) ∧
      (analyticToNativePic0Equiv analyticFourierEquiv37 x₀).toAddMonoidHom.comp
          (analyticBiholomorphPicZero analyticDiamond37) =
        (DistribSMul.toAddMonoidHom (Pic0 ℂ (laurentBaseChange ℂ F₀)) σ).comp
          (analyticToNativePic0Equiv analyticFourierEquiv37 x₀).toAddMonoidHom ∧
      (analyticToNativePic0Equiv analyticFourierEquiv37 x₀).toAddMonoidHom.comp
          (analyticBiholomorphPicZero analyticDiamond37.symm) =
        (DistribSMul.toAddMonoidHom (Pic0 ℂ (laurentBaseChange ℂ F₀)) σ⁻¹).comp
          (analyticToNativePic0Equiv analyticFourierEquiv37 x₀).toAddMonoidHom :=
  analyticDiamond_matches_arithmetic 37 delta37 ι
    ⟨hecke37_diamondMatrix, hecke37_diamondMatrix_mem⟩ (primeDiamond hecke37_good)
    (Units.ext hecke37_diamondMatrix_label) x₀

#print axioms analyticDiamond37_ofQuotient
#print axioms analyticDiamond37_symm_ofQuotient
#print axioms analyticDiamond37_matches_arithmetic

end
end Paper60.OggPort
