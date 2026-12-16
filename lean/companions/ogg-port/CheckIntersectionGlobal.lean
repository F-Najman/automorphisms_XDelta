import CheckIntersectionSheetOrdinary
import CheckIntersectionSheetPath
import CheckIntersectionSheetPoles
import CheckIntersectionSheetSum

/-! # The global Cauchy differential for one orientation of the Hecke correspondence -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 160000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "I" => complexHecke_isIntegral N Δ ℓ
local notation "topPt" => AlgebraicCurve.Place ℂ Lc
local notation "E" => analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
local notation "P" => heckeSourcePoint N Δ ℓ hg
local notation "g" => AlgebraicCurve.genus ℂ Fc
local notation "hfg" => (intermediateFourierFieldGenerators N Δ).2

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := hfg
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : HasCanonicalDivisor (K := ℂ) (F := Fc) := by
  obtain ⟨x, hx, hfd⟩ := hfg
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  exact hasCanonicalDivisor_of_isCurveOver

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : CompactSpace Y := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- All auxiliary poles are computed on the original ramified correspondence.
Only paths through the frame are required to be unramified. -/
theorem heckeKernelExpansion (f : Frame ℂ Fc g) (T : Finset topPt)
    (φ ψ η θ : Fc →ₐ[ℂ] Lc) (a b A B : FiniteHolomorphicMap Y X)
    (o : X) (hf : ∀ i, f.point i ≠ E o)
    (hgen : ∀ i, GenericPair N Δ ℓ hg T φ ψ η b a A (f.point i))
    (hun : ∀ i, UnramifiedPair φ ψ (I φ) (I ψ) η θ (I η) (f.point i))
    (ha : ∀ w, GenericTop N Δ ℓ hg T w → localMultiplicity a (P w) = 1)
    (hφ : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w φ b)
    (hψ : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w ψ a)
    (hη : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w η A)
    (hθ : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w θ B)
    (hB : ∀ w ∈ heckeSourceInterior N Δ ℓ, B (P w) = (E).symm (Place.restrictAlong θ (I θ) w))
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite)
    (havoid : ∀ z, (P).symm z ∉ T → B z ≠ o ∧ ¬ ∃ y, a y = A z ∧ b y = B z) :
    HasKernelExpansion a b A B
      (kernelForm f hfg (analyticFourierEquiv N Δ) a b A B o)
      (pathPoles f P φ ψ (I φ) (I ψ) η θ (I η) (I θ) -
        (RiemannSurface.degree a : ℂ) • fibrePoles B o) := by
  classical
  obtain ⟨r,hr,hr₀,hr₁⟩ := exists_sheetSum N Δ ℓ hg f T φ ψ η θ b a A hgen ha
  apply HasKernelExpansion.of_sheet_poles o
    (fun z => sheetCoeff f hfg (analyticFourierEquiv N Δ) b B o (chartAt ℂ z)) r
    (coeff_kernelForm f hfg (analyticFourierEquiv N Δ) a b A B o) hr
  intro z q hq
  by_cases hy : ∀ i, f.point i ≠ E (b q)
  · rw [hr₀ z q hq hy]
    exact hasSheetExpansion_ordinary f hfg (analyticFourierEquiv N Δ) a b A B o z q hf hy hq hfin
  push Not at hy
  obtain ⟨j,hj⟩ := hy
  have hw : (P).symm q ∈ Place.fiberAlong φ (I φ) (f.point j) := by
    rw [(hgen j).first_iff, Equiv.apply_symm_apply, hj, Equiv.symm_apply_apply]
  have hz : (P).symm z ∈ Place.fiberAlong η (I η) (Place.restrictAlong ψ (I ψ) ((P).symm q)) := by
    rw [(hgen j).second_iff _ hw, Equiv.apply_symm_apply, Equiv.apply_symm_apply, hq]
  obtain ⟨hzo,hne⟩ := havoid z ((hgen j).second _ hw _ hz).avoid
  have hm := ha _ ((hgen j).first _ hw)
  rw [Equiv.apply_symm_apply] at hm
  rw [hr₁ z q j hq hj, ite_eq_right hzo, sub_zero]
  exact hasSheetExpansion_of_path N Δ ℓ hg f T φ ψ η θ a b A B o j q z
    (hgen j) (hun j) hm hφ hψ hη hθ hB hq hj hf hzo (fun he => hne ⟨q,hq,he.symm⟩)

#print axioms heckeKernelExpansion

end
end Paper60.OggPort.Cauchy
