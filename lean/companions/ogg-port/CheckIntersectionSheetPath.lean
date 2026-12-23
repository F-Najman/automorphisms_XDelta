import CheckIntersectionDerivativeLift
import CheckIntersectionDerivativeRatio
import CheckIntersectionGeneric
import CheckIntersectionSheetMoving

/-! # The correction on a sheet through a frame point

The unramified projection gives a unique local lift of the moving point.
In native uniformizers its simple pole has coefficient equal to the
contribution of the corresponding two-step path.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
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

theorem hasSheetExpansion_of_path (f : Frame ℂ Fc g) (T : Finset topPt)
    (φ ψ η θ : Fc →ₐ[ℂ] Lc) (a b A B : FiniteHolomorphicMap Y X)
    (o : X) (j : Fin g) (q z : Y)
    (hgen : GenericPair N Δ ℓ hg T φ ψ η b a A (f.point j))
    (hun : UnramifiedPair φ ψ (I φ) (I ψ) η θ (I η) (f.point j))
    (ha : localMultiplicity a q = 1)
    (hφ : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w φ b)
    (hψ : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w ψ a)
    (hη : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w η A)
    (hθ : ∀ w ∈ heckeSourceInterior N Δ ℓ, HeckeDerivative N Δ ℓ hg w θ B)
    (hB : ∀ w ∈ heckeSourceInterior N Δ ℓ, B (P w) = (E).symm (Place.restrictAlong θ (I θ) w))
    (haq : a q = A z) (hj : f.point j = E (b q))
    (hf : ∀ i, f.point i ≠ E o) (hzo : B z ≠ o) (hzq : B z ≠ b q) :
    HasSheetExpansion a b A B z q
      (sheetCoeff f hfg (analyticFourierEquiv N Δ) b B o (chartAt ℂ z))
      (pairTerm φ ψ (I ψ) η θ (I θ) (f.point j) ((P).symm q) ((P).symm z) (f.basis j)) := by
  have hx : (P).symm q ∈ Place.fiberAlong φ (I φ) (f.point j) := by
    rw [hgen.first_iff, Equiv.apply_symm_apply, hj, Equiv.symm_apply_apply]
  have hy : (P).symm z ∈ Place.fiberAlong η (I η)
      (Place.restrictAlong ψ (I ψ) ((P).symm q)) := by
    rw [hgen.second_iff _ hx, Equiv.apply_symm_apply, Equiv.apply_symm_apply, haq]
  have hw := (hgen.first _ hx).interior
  have hz := (hgen.second _ hx _ hy).interior
  have ht := hB _ hz
  rw [Equiv.apply_symm_apply, (E).eq_symm_apply] at ht
  obtain ⟨p, hp, hpc, hpa, he, hu⟩ := exists_chart_lift a.holomorphic A.holomorphic haq ha
  have hratio := pairTerm_of_lift (p := p) (hφ _ hw) (hψ _ hw) (hη _ hz) (hθ _ hz)
    hw hz hun hx hy
  simp only [Equiv.apply_symm_apply] at hratio
  obtain ⟨hd, _, hr⟩ := hratio hpc hp he (f.basis j)
  rw [hr, ← ht]
  exact hasSheetExpansion_moving f hfg (analyticFourierEquiv N Δ) a b A B o z q j p
    hf hj hzo hzq haq hp hpc hpa hu hd

#print axioms hasSheetExpansion_of_path

end
end Paper60.OggPort.Cauchy
