import HeckeBirational
import HeckeTransfer
import HeckeAnalyticLegs

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false
set_option quotPrecheck false

open Paper60.OggPort Paper60.Hecke Paper60.GonalityBridge Paper60.OggHecke
open ModularCurve AlgebraicCurve Paper60.OggPort.Cauchy
open TauCeti.RiemannSurface MeromorphicFunction Filter Topology
open scoped Manifold UpperHalfPlane Classical

noncomputable section
namespace Paper60.Weighted
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]
   (hg : ¬ ℓ ∣ N)

local notation "F" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Ft" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "E" => analyticFourierEquiv N Δ
local notation "P" => heckeSourcePoint N Δ ℓ hg
local notation "V" => heckeSourceInterior N Δ ℓ
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : CompactSpace Y := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : IsCurveOver ℂ F := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Ft := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local notation "a" => firstProjection N ℓ Δ
local notation "b" => secondProjection N ℓ Δ hg

/-- Pullback by the first leg of the correspondence. -/
def firstPull : MeromorphicFunction X →ₐ[ℂ] MeromorphicFunction Y :=
  MeromorphicFunction.comapₐ a (a).holomorphic (a).nonconstant

/-- Pullback by the second leg followed by a chosen automorphism. -/
def secondPull (v : Analytic.Aut (gammaDelta N Δ)) :
    MeromorphicFunction X →ₐ[ℂ] MeromorphicFunction Y :=
  MeromorphicFunction.comapₐ (v ∘ b) ((v.mdifferentiable (by simp)).comp (b).holomorphic)
    (by
      obtain ⟨x,y,h⟩ := (b).nonconstant
      exact ⟨x,y,fun he => h (v.injective he)⟩)

/-- The two meromorphic pullbacks on the actual compact Riemann surfaces
generate the source field. This is the function-field formulation of
birationality onto the image. -/
theorem analytic_birational (v : Analytic.Aut (gammaDelta N Δ)) :
    IntermediateField.adjoin ℂ (Set.range (firstPull N Δ ℓ) ∪
      Set.range (secondPull N Δ ℓ hg v)) = ⊤ := by
  obtain ⟨e,he⟩ := exists_heckeSource_field N Δ ℓ hg
  refine transfer_generation E e _ _ α (translatedProjection N Δ ℓ v) ?_ ?_ ?_
  · exact analytic_leg N Δ ℓ hg e he α a (a).holomorphic (a).nonconstant
      (heckeSourcePoint_first N Δ ℓ hg)
  · unfold secondPull
    exact analytic_leg N Δ ℓ hg e he _ _ _ _ (heckeSourcePoint_secondTranslated N Δ ℓ hg v)
  · exact hecke_birational ℂ hg (analyticAutComplex N Δ v)

/-- Lemma 5.4(a) with the positive diamond in the paper's normalization. -/
theorem marked_birational :
    IntermediateField.adjoin ℂ (Set.range (firstPull N Δ ℓ) ∪
      Set.range (secondPull N Δ ℓ hg
        (analyticDiamond N Δ (goodPrimeDiamondRepresentative N ℓ hg)))) = ⊤ :=
  analytic_birational N Δ ℓ hg _

end Paper60.Weighted
