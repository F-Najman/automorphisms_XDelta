import CheckAnalyticPicard
import CheckAnalyticHecke37
import CheckAnalyticField37Comparison

/-! The compact Picard comparison for the level-37 Hecke pilot. -/

namespace Paper60.OggPort

open TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

section Level37

open CongruenceSubgroup Subgroup.CompactifiedQuotient Paper60.Hecke ModularCurve AlgebraicCurve
open scoped MatrixGroups UpperHalfPlane

local notation "G₃₇" => Analytic.projectiveGroup (gammaDelta 37 delta37)
local notation "X₃₇" => Subgroup.CompactifiedQuotient G₃₇
local notation "F₀" => xHFunctionField 37 delta37
local notation "F₅" => xHTopFunctionFieldC ℚ 37 delta37 (37 * 5)

local instance : CompactSpace X₃₇ :=
  (gammaDelta 37 delta37).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : CompactSpace (Analytic.projectiveGroup (sourceGroup 37 5 delta37)).CompactifiedQuotient := by
  have : (sourceGroup 37 5 delta37).FiniteIndex := by
    unfold sourceGroup
    infer_instance
  exact (sourceGroup 37 5 delta37).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : Fact (Nat.Prime 5) := ⟨by norm_num⟩

theorem analyticFourierPlace37_eq
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH 37 delta37) F₀) (t : ℍ) :
    analyticToNativePlaceEquiv analyticFourierEquiv37 (ofQuotient (Quotient.mk'' t)) = D.pt t :=
  analyticFourierPlace_eq 37 delta37 D t

set_option linter.concreteInstances false in
theorem hecke37_picard_conjugates_transpose
    (e : MeromorphicFunction X₃₇ ≃ₐ[ℂ] laurentBaseChange ℂ F₀)
    (x₀ : X₃₇)
    (D : ComplexPlaceDictionaryOf (CohCarrier.GammaH 37 delta37) F₀)
    (D' : ComplexPlaceDictionaryOf (CohCarrier.GammaH 37 delta37 ⊓ Gamma0 (37 * 5)) F₅)
    (he : ∀ t : ℍ, analyticToNativePlaceEquiv e (ofQuotient (Quotient.mk'' t)) = D.pt t)
    (h₀ : HeckeBetaHDefined 37 delta37 5)
    (hα : HeckeAlphaHBarIntegral ℂ 37 delta37 5)
    (hβ : HeckeBetaHBarIntegral ℂ 37 delta37 5)
    [HasPrincipalDivisors ℂ (laurentBaseChange ℂ F₅)]
    (hFI : FundamentalIdentityAlong ℂ (heckeAlphaHBar ℂ 37 delta37 5) hα)
    (hfin : FiniteAlong ℂ (heckeBetaHBar ℂ 37 delta37 5))
    (hN : NormFormulaAlong ℂ (heckeBetaHBar ℂ 37 delta37 5) hfin) :
    (analyticToNativePic0Equiv e x₀).toAddMonoidHom.comp (picardAction 37 5 delta37 hecke37_good) =
      (heckePic0HBarTranspose hα hβ hFI hfin hN).comp (analyticToNativePic0Equiv e x₀).toAddMonoidHom :=
  heckePicard_conjugates_transpose 37 delta37 5 hecke37_good neg_one_mem_delta37 e x₀ D D'
    he h₀ hα hβ hFI hfin hN

theorem hecke37_fourierPicard_conjugates_transpose (x₀ : X₃₇) :
    letI := complexHeckeTop_hasPrincipalDivisors 37 delta37 5
    let α := heckeAlphaHBar ℂ 37 delta37 5
    let β := heckeBetaHBar ℂ 37 delta37 5
    let hα := complexHecke_isIntegral 37 delta37 5 α
    let hβ := complexHecke_isIntegral 37 delta37 5 β
    let hFI := complexHecke_fundamentalIdentityAlong 37 delta37 5 α hα
    let hfin := complexHecke_finiteAlong 37 delta37 5 β
    let hN := complexHecke_normFormulaAlong 37 delta37 5 β hfin
    (analyticToNativePic0Equiv analyticFourierEquiv37 x₀).toAddMonoidHom.comp
        (picardAction 37 5 delta37 hecke37_good) =
      (heckePic0HBarTranspose hα hβ hFI hfin hN).comp
        (analyticToNativePic0Equiv analyticFourierEquiv37 x₀).toAddMonoidHom :=
  hecke_fourierPicard_conjugates_transpose 37 delta37 5 hecke37_good neg_one_mem_delta37 x₀

end Level37

#print axioms analyticFourierPlace37_eq
#print axioms hecke37_picard_conjugates_transpose
#print axioms hecke37_fourierPicard_conjugates_transpose

#print axioms analyticToNativePic0Equiv_mk

#print axioms normalizedNativePlaceEquiv_ord
#print axioms analyticToNativePlaceEquiv_ord

#print axioms analyticPicZero_exists_disjoint
#print axioms analyticPicZero_hom_ext_off_finite

end

end Paper60.OggPort
