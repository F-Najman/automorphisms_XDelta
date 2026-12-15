import CheckRibetUnitTate
import Paper60.CMBridgeWork.ThetaExactLevel

/-! # Exact level and the ordinary-prime criterion for Proposition 6.1 -/

set_option autoImplicit false

namespace Paper60.OggPort.Ribet

open CMBridgeWork CMBridgeWork.IdealCharacters NumberField Ideal TauCeti CMThetaForms
open scoped NumberField MatrixGroups

/-- All repeated exponents are recovered from local newness. -/
theorem repeatedExponents : RepeatedExponents := by
  intro K _ _ σ D hK hd N g x hf hg ℓ _ _ _ _
  rw [(hg.exact_of_primitive hK hd hf x.2.property).1]

theorem OrdinaryInput.reciprocity (ho : OrdinaryInput) : Reciprocity :=
  (ho.reciprocity_iff_repeated).mpr repeatedExponents

theorem UnitInertia.reciprocity (hu : UnitInertia) : Reciprocity :=
  hu.ordinary.reciprocity

namespace GammaOneOrdinaryLine
variable (ho : GammaOneOrdinaryLine)

include ho

theorem reciprocity : Reciprocity := ho.ordinary.reciprocity

theorem heckeRibet {K : Type} [Field K] [NumberField K] (σ : K →+* ℂ) {D : ℕ}
    (hK : Module.finrank ℚ K = 2) (hD : discr K = -(D : ℤ)) : HeckeRibet K σ D :=
  heckeRibet_iff_away.mpr ho.ordinary.away K σ D hK hD

theorem count : DimensionBridge.RibetHeckeCount :=
  ho.ordinary.away.heckeCount

theorem cm_upper {N : ℕ} [NeZero N]
    {χ : (ZMod N)ˣ →* ℂˣ} (he : DimensionBridge.IsEvenChar χ) :
    (Module.finrank ℂ (DimensionBridge.cmSubspace N χ) : ℤ) ≤ DimensionBridge.B N χ :=
  (reciprocity ho).cm_upper he

theorem sectionSeven (N : ℕ) [NeZero N] (hn : 200 < N)
    (hex : N ∉ Levels.exactLevels) (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (SectionSeven.cmSubspaceDelta N Δ) + 1 <
      Analytic.genus (gammaDelta N Δ) :=
  (reciprocity ho).sectionSeven N hn hex Δ hs

end GammaOneOrdinaryLine

#print axioms repeatedExponents
#print axioms OrdinaryInput.reciprocity
#print axioms UnitInertia.reciprocity
#print axioms GammaOneOrdinaryLine.reciprocity
#print axioms GammaOneOrdinaryLine.heckeRibet
#print axioms GammaOneOrdinaryLine.count
#print axioms GammaOneOrdinaryLine.cm_upper
#print axioms GammaOneOrdinaryLine.sectionSeven

end Paper60.OggPort.Ribet
