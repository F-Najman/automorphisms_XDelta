import CheckAnalyticFieldComparison
import Definitions.Def_ModularCurve_QAdicPlaceMod
import Paper60.ExceptionalLevels
import TauCeti.NumberTheory.ModularForms.QExpansion.FunctionField

/-! Level-37 specializations of the analytic Fourier field comparison and its cusp orders. -/

namespace Paper60.OggPort

open CongruenceSubgroup TauCeti TauCeti.RiemannSurface UpperHalfPlane MulAction
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups Topology

noncomputable section

abbrev group37 : Subgroup SL(2, ℤ) := gammaDelta 37 delta37

/-- The width-one cusp datum at infinity on the intermediate level-37 curve. -/
def cuspDatumInfty37 : (Analytic.projectiveGroup group37).CuspDatum :=
  analyticCuspDatumInfty 37 delta37

/-- The ordinary Laurent expansion at infinity on the intermediate level-37 curve. -/
def analyticQExpansion37 : MeromorphicFunction (Analytic.Curve group37) →ₐ[ℂ] LaurentSeries ℂ :=
  analyticQExpansion 37 delta37

theorem analyticQExpansion37_apply (F : MeromorphicFunction (Analytic.Curve group37)) :
    analyticQExpansion37 F = TauCeti.UpperHalfPlane.laurentQExpansion 1
      (fun z ↦ F.finitePart (ofQuotient (Quotient.mk _ z))) :=
  analyticQExpansion_apply 37 delta37 F

/-- The ordinary parameter pulls back to the thirty-seventh power of the principal parameter. -/
theorem analyticQExpansion37_pullback (F : MeromorphicFunction (Analytic.Curve group37)) :
    laurentQExpansion (cuspDatumInftyGamma 37)
      (compactifiedQuotientComap (Subgroup.map_mono
        ((Gamma_le_Gamma1 37).trans (gamma1_le_gammaDelta 37 delta37)) :
          (Gamma 37).map sl2zToPSL2R ≤ Analytic.projectiveGroup group37) F) =
      LaurentSeries.expand ℂ 37 (analyticQExpansion37 F) := by
  apply laurentQExpansion_compactifiedQuotientComap
  · rfl
  · simp [analyticCuspDatumInfty]

def analyticJ37 : MeromorphicFunction (Analytic.Curve group37) :=
  analyticJ 37 delta37

theorem analyticQExpansion37_j : analyticQExpansion37 analyticJ37 = ModularCurve.jqModC ℂ :=
  analyticQExpansion_j 37 delta37

theorem complexFourierField37 :
    ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37) =
      ModularCurve.qExpFunctionFieldC ℂ group37 :=
  complexFourierField 37 delta37

theorem complexFourierField37_le_analytic :
    ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37) ≤
      analyticQExpansion37.fieldRange :=
  complexFourierField_le_analytic 37 delta37

theorem realizeOf_eventuallyEq_analytic37
    (F : MeromorphicFunction (Analytic.Curve group37))
    (x : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37))
    (hx : analyticQExpansion37 F = (x : LaurentSeries ℂ)) (τ : ℍ) :
    (fun z : ℂ ↦ F.finitePart (ofQuotient (Quotient.mk _ (ofComplex z)))) =ᶠ[𝓝[≠] (τ : ℂ)]
      fun z : ℂ ↦ ModularCurve.realizeOf (CohCarrier.GammaH 37 delta37) x (ofComplex z) :=
  realizeOf_eventuallyEq_analytic 37 delta37 F x hx τ

theorem analyticOrder37_mul_stabilizer_eq_nativeOrder_mul_ramification
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH 37 delta37)
      (ModularCurve.xHFunctionField 37 delta37))
    (F : MeromorphicFunction (Analytic.Curve group37))
    (x : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37))
    (hx : analyticQExpansion37 F = (x : LaurentSeries ℂ)) (hx₀ : x ≠ 0) (τ : ℍ) :
    (Nat.card (stabilizer (Analytic.projectiveGroup group37) τ) : WithTop ℤ) *
      MeromorphicFunction.order (ofQuotient (Quotient.mk _ τ)) F =
        (((D.ramification τ : ℤ) * (D.pt τ).ord x : ℤ) : WithTop ℤ) :=
  analyticOrder_mul_stabilizer_eq_nativeOrder_mul_ramification 37 delta37 D F x hx hx₀ τ

local instance : CompactSpace (Analytic.Curve group37) :=
  group37.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem mem_nativePlace37_iff_mem_analyticPlace
    (D : ModularCurve.ComplexPlaceDictionaryOf (CohCarrier.GammaH 37 delta37)
      (ModularCurve.xHFunctionField 37 delta37))
    (F : MeromorphicFunction (Analytic.Curve group37))
    (x : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37))
    (hx : analyticQExpansion37 F = (x : LaurentSeries ℂ)) (τ : ℍ) :
    x ∈ (D.pt τ).toValuationSubring ↔
      F ∈ (MeromorphicFunction.place (ofQuotient (Quotient.mk _ τ))).integers :=
  mem_nativePlace_iff_mem_analyticPlace 37 delta37 D F x hx τ

theorem j_mem_complexFourierField37 : ModularCurve.jqModC ℂ ∈
    ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37) :=
  j_mem_complexFourierField 37 delta37

/-- The native q-adic place at the cusp at infinity of the intermediate Fourier field. -/
def nativeCuspInfty37 := ModularCurve.qInftyPlaceMod ℂ j_mem_complexFourierField37

/-- The canonical Laurent expansion identifies the normalized orders at infinity. -/
theorem ord_nativeCuspInfty37_eq_analyticOrder
    (F : MeromorphicFunction (Analytic.Curve group37))
    (x : ModularCurve.laurentBaseChange ℂ (ModularCurve.xHFunctionField 37 delta37))
    (hx : analyticQExpansion37 F = (x : LaurentSeries ℂ)) :
    nativeCuspInfty37.ord x = (MeromorphicFunction.place (ofCusp cuspDatumInfty37.cuspOrbit)).ord F := by
  by_cases hx₀ : x = 0
  · have hF : F = 0 := analyticQExpansion37.injective (by simpa [hx₀] using hx)
    simp [hx₀, hF]
  have hF : F ≠ 0 := by
    rintro rfl
    apply hx₀
    apply Subtype.ext
    simpa using hx.symm
  apply WithTop.coe_injective
  rw [nativeCuspInfty37, ModularCurve.ord_qInftyPlaceMod, MeromorphicFunction.coe_ord_place _ hF]
  change (((x : LaurentSeries ℂ).order : ℤ) : WithTop ℤ) = _
  have hval : (x : LaurentSeries ℂ) ≠ 0 := fun h ↦ hx₀ (Subtype.ext h)
  rw [HahnSeries.order_eq_orderTop_of_ne_zero hval, ← hx]
  exact orderTop_laurentQExpansion cuspDatumInfty37 F

#print axioms analyticQExpansion37_apply
#print axioms analyticQExpansion37_pullback
#print axioms analyticQExpansion37_j
#print axioms complexFourierField37
#print axioms complexFourierField37_le_analytic
#print axioms realizeOf_eventuallyEq_analytic37
#print axioms analyticOrder37_mul_stabilizer_eq_nativeOrder_mul_ramification
#print axioms mem_nativePlace37_iff_mem_analyticPlace
#print axioms ord_nativeCuspInfty37_eq_analyticOrder

end
end Paper60.OggPort
