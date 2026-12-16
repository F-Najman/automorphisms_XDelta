import CheckIntersectionDerivative
import CheckIntersectionInterior

/-! # The two Hecke projections in native coordinates

Both translated and untranslated projections have derivative given by
the pulled-back coordinate differential. The argument works at every
interior source place, including the ramification points.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve ModularCurve Paper60.OggHecke
open CongruenceSubgroup Paper60.GonalityBridge Paper60.Hecke
open Subgroup.CompactifiedQuotient Filter TauCeti.RiemannSurface
open scoped MatrixGroups UpperHalfPlane Manifold Topology

noncomputable section

private theorem exists_source_field_of_eq
    (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ)
    (Γ Γ' : Subgroup SL(2, ℤ)) (F : IntermediateField ℚ (LaurentSeries ℚ))
    [CompactSpace (Analytic.Curve Γ)]
    (h : Γ = gammaDelta M H) (h' : Γ' = CohCarrier.GammaH M H)
    (hF : F = xHFunctionField M H) :
    ∃ e : MeromorphicFunction (Analytic.Curve Γ) ≃ₐ[ℂ] laurentBaseChange ℂ F,
      ∀ (D : ComplexPlaceDictionaryOf Γ' F) (z : ℍ),
        analyticToNativePlaceEquiv e (ofQuotient (Quotient.mk'' z)) = D.pt z := by
  subst Γ Γ' F
  exact ⟨analyticFourierEquiv M H, analyticFourierPlace_eq M H⟩

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]
   (hg : ¬ ℓ ∣ N)

local instance : NeZero ℓ := ⟨(Fact.out : ℓ.Prime).ne_zero⟩
local notation "Γ₀" => CohCarrier.GammaH N Δ
local notation "Γℓ" => Γ₀ ⊓ Gamma0 (N * ℓ)
local notation "Fℓ" => xHTopFunctionFieldC ℚ N Δ (N * ℓ)
local notation "Lc" => laurentBaseChange ℂ Fℓ
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Aut" => Analytic.Aut (gammaDelta N Δ)
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ
local notation "a" => firstProjection N ℓ Δ
local notation "b" => secondProjection N ℓ Δ hg
local notation "I" => complexHecke_isIntegral N Δ ℓ
local notation "E" => analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
local notation "P" => heckeSourcePoint N Δ ℓ hg
local notation "topPt" => Place ℂ Lc
local notation "basePt" => Place ℂ Fc

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : CompactSpace Y := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

theorem exists_heckeSource_field :
    ∃ e : MeromorphicFunction Y ≃ₐ[ℂ] Lc, ∀ w ∈ heckeSourceInterior N Δ ℓ,
      analyticToNativePlaceEquiv e (P w) = w := by
  let H := Δ.comap (ZMod.unitsMap (dvd_mul_right N ℓ))
  have h : Γℓ = CohCarrier.GammaH (N * ℓ) H :=
    CohCarrier.gammaH_inf_gamma0_mul_eq_gammaH_comap_unitsMap N ℓ Δ
  obtain ⟨e, he⟩ := exists_source_field_of_eq (N * ℓ) H (sourceGroup N ℓ Δ) Γℓ Fℓ
    ((heckeSourceGroup hg).trans (h.trans (gammaH_eq_gammaDelta _ _))) h
    (xHTopFunctionFieldC_mul_eq_xHFunctionField_comap_unitsMap N ℓ Δ)
  refine ⟨e, ?_⟩
  rintro _ ⟨D, z, rfl⟩
  rw [heckeSourcePoint_pt, he D z]

theorem eventually_heckeSourceInterior (w : topPt) (hw : w ∈ heckeSourceInterior N Δ ℓ) :
    ∀ᶠ y in 𝓝 (P w), (P).symm y ∈ heckeSourceInterior N Δ ℓ := by
  have hf := (finite_compl_heckeSourceInterior N Δ ℓ hg).preimage (P).symm.injective.injOn
  have hm : P w ∈ ((P).symm ⁻¹' (heckeSourceInterior N Δ ℓ)ᶜ)ᶜ := by
    simpa using hw
  filter_upwards [hf.isClosed.isOpen_compl.mem_nhds hm] with y hy
  exact not_not.mp hy

/-- The selected source uniformizer evaluated on the analytic curve. -/
def heckeSourceCoord (w : topPt) (y : Y) : ℂ :=
  ((P).symm y).evalAt w.dCoordFn

/-- The selected base uniformizer evaluated on the analytic curve. -/
def heckeBaseCoord (x : basePt) (y : X) : ℂ :=
  (E y).evalAt x.dCoordFn

theorem heckeSourceCoord_simple (w : topPt) (hw : w ∈ heckeSourceInterior N Δ ℓ) :
    let r := heckeSourceCoord N Δ ℓ hg w ∘ (chartAt ℂ (P w)).symm
    let s := chartAt ℂ (P w) (P w)
    AnalyticAt ℂ r s ∧ r s = 0 ∧ deriv r s ≠ 0 := by
  obtain ⟨e, he⟩ := exists_heckeSource_field N Δ ℓ hg
  have ht := (chartAt ℂ (P w)).tendsto_symm (mem_chart_source ℂ (P w))
  have hr : (fun s => (analyticToNativePlaceEquiv e ((chartAt ℂ (P w)).symm s)).evalAt w.dCoordFn)
      =ᶠ[𝓝 (chartAt ℂ (P w) (P w))] heckeSourceCoord N Δ ℓ hg w ∘ (chartAt ℂ (P w)).symm := by
    filter_upwards [ht.eventually (eventually_heckeSourceInterior N Δ ℓ hg w hw)] with s hs
    have h := he _ hs
    rw [Equiv.apply_symm_apply] at h
    rw [h]
    rfl
  have h := native_coord_simple e (P w)
  dsimp only at h
  rw [he w hw] at h
  exact ⟨h.1.congr hr, hr.eq_of_nhds.symm.trans h.2.1, hr.deriv_eq ▸ h.2.2⟩

/-- Formula for the derivative after any change of the source parameter. -/
def HeckeDerivative (w : topPt) (φ : Fc →ₐ[ℂ] Lc) (r : Y → X) : Prop :=
  ∀ {p : ℂ → Y} {s d : ℂ}, ContinuousAt p s → p s = P w →
    HasDerivAt (heckeSourceCoord N Δ ℓ hg w ∘ p) d s →
    let x := Place.restrictAlong φ (I φ) w
    HasDerivAt (heckeBaseCoord N Δ x ∘ r ∘ p)
      (value w (Differential.pullbackAlong φ x.dCoord) * d) s

theorem heckeDerivative_of_interior (w : topPt) (hw : w ∈ heckeSourceInterior N Δ ℓ)
    (φ : Fc →ₐ[ℂ] Lc) (r : Y → X)
    (hr : ∀ z ∈ heckeSourceInterior N Δ ℓ, r (P z) = (E).symm (Place.restrictAlong φ (I φ) z)) :
    HeckeDerivative N Δ ℓ hg w φ r := by
  obtain ⟨e, he⟩ := exists_heckeSource_field N Δ ℓ hg
  intro p s d hp hp₀ hd
  have ht : Tendsto p (𝓝 s) (𝓝 (P w)) := hp₀ ▸ hp.tendsto
  have hnear := eventually_heckeSourceInterior N Δ ℓ hg w hw
  have he' : ∀ᶠ y in 𝓝 (P w), analyticToNativePlaceEquiv e y = (P).symm y := by
    filter_upwards [hnear] with y hy
    simpa only [Equiv.apply_symm_apply] using he _ hy
  have hd' : HasDerivAt (fun z => (analyticToNativePlaceEquiv e (p z)).evalAt
      (analyticToNativePlaceEquiv e (P w)).dCoordFn) d s := by
    apply hd.congr_of_eventuallyEq
    filter_upwards [ht.eventually he'] with z hz
    rw [he w hw, hz]
    rfl
  have hq : ∀ᶠ y in 𝓝 (P w), (E ∘ r) y = Place.restrictAlong φ (I φ)
      (analyticToNativePlaceEquiv e y) := by
    filter_upwards [hnear, he'] with y hy hy'
    have h := hr _ hy
    rw [Equiv.apply_symm_apply] at h
    rw [Function.comp_apply, h, Equiv.apply_symm_apply, hy']
  have h := native_hasDerivAt_projection (heckeTopFourierFieldGenerators N Δ ℓ).2 e
    φ (I φ) hp hp₀ hd' (E ∘ r) hq
  rw [hq.self_of_nhds, he w hw] at h
  exact h

theorem heckeDerivative_first (w : topPt) (hw : w ∈ heckeSourceInterior N Δ ℓ) :
    HeckeDerivative N Δ ℓ hg w α a :=
  heckeDerivative_of_interior N Δ ℓ hg w hw α a (heckeSourcePoint_first N Δ ℓ hg)

theorem heckeDerivative_second (w : topPt) (hw : w ∈ heckeSourceInterior N Δ ℓ) :
    HeckeDerivative N Δ ℓ hg w β b :=
  heckeDerivative_of_interior N Δ ℓ hg w hw β b (heckeSourcePoint_second N Δ ℓ hg)

theorem heckeDerivative_firstTranslated (u : Aut) (w : topPt) (hw : w ∈ heckeSourceInterior N Δ ℓ) :
    HeckeDerivative N Δ ℓ hg w (firstTranslatedProjection N Δ ℓ u) (u ∘ a) :=
  heckeDerivative_of_interior N Δ ℓ hg w hw _ _ (heckeSourcePoint_firstTranslated N Δ ℓ hg u)

theorem heckeDerivative_secondTranslated (v : Aut) (w : topPt) (hw : w ∈ heckeSourceInterior N Δ ℓ) :
    HeckeDerivative N Δ ℓ hg w (translatedProjection N Δ ℓ v) (v ∘ b) :=
  heckeDerivative_of_interior N Δ ℓ hg w hw _ _ (heckeSourcePoint_secondTranslated N Δ ℓ hg v)

#print axioms heckeSourceCoord_simple
#print axioms heckeDerivative_first
#print axioms heckeDerivative_second
#print axioms heckeDerivative_firstTranslated
#print axioms heckeDerivative_secondTranslated

end
end Paper60.OggPort.Cauchy
