import ArithmeticDescent
import CheckIntersectionDerivativeHecke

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

/-- Recover pullback on the whole compactification from the action on
interior places. Equality of finite parts on a cofinite set suffices. -/
theorem analytic_leg (e : MeromorphicFunction Y ≃ₐ[ℂ] Ft)
    (he : ∀ w ∈ V, analyticToNativePlaceEquiv e (P w) = w)
    (φ : F →ₐ[ℂ] Ft) (r : Y → X) (hr : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) r)
    (hn : ∃ x y, r x ≠ r y)
    (h : ∀ W ∈ V, r (P W) =
      (analyticToNativePlaceEquiv E).symm
        (Place.restrictAlong φ (complexHecke_isIntegral N Δ ℓ φ) W)) (f : MeromorphicFunction X) :
    e (MeromorphicFunction.comapₐ r hr hn f) = φ (E f) := by
  apply e.symm.injective
  rw [AlgEquiv.symm_apply_apply]
  apply MeromorphicFunction.eq_of_eventuallyEq_finitePart
  intro x
  apply Filter.Eventually.filter_mono (nhdsNE_le_cofinite x)
  have hc : ∀ᶠ y in cofinite, (P).symm y ∈ V := by
    apply Filter.mem_cofinite.mpr
    apply ((finite_compl_heckeSourceInterior N Δ ℓ hg).image (P)).subset
    exact fun y hy => ⟨(P).symm y,hy, (P).apply_symm_apply _⟩
  filter_upwards [hc] with y hy
  obtain ⟨w,rfl⟩ := (P).surjective y
  rw [Equiv.symm_apply_apply] at hy
  rw [MeromorphicFunction.comapₐ_apply, finitePart_comap, Function.comp_apply,
    ← native_evalAt E, h w hy, Equiv.apply_symm_apply, evalAt_pullback,
    ← native_evalAt e, AlgEquiv.apply_symm_apply, he w hy]

end Paper60.Weighted
