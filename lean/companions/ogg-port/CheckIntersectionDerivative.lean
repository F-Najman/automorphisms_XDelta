import CheckIntersectionNative
import CheckIntersectionEvaluationFrame
import Theorems.Thm_AlgebraicCurve_Place_readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv

/-! # Derivatives in the native coordinate

The value of a Kähler differential gives the ordinary derivative when
the source parameter is the uniformizer selected at the place. For any
other parameter the derivative acquires the derivative of that uniformizer.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Filter IsManifold TauCeti.RiemannSurface
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open P2MW.S_AlgebraicCurve_exists_ball_abelJacobiVec_restrictAlong_sub_sub_mem_pathPeriodLattice.AlgebraicCurve.AbelJacobiPullbackProof (evalAt_restrictAlong)
open scoped Manifold Topology ContDiff

noncomputable section

variable {T : Type} [Field T] [Algebra ℂ T] [IsCurveOver ℂ T]
  (hfg : ∃ t : T, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set T)) T)

local notation "V" => Place ℂ T

section PlaceChart

variable [TopologicalSpace (Place ℂ T)] [ChartedSpace ℂ (Place ℂ T)] [T2Space (Place ℂ T)]
    (hT : ∀ t : T, t ≠ 0 → ∀ v : Place ℂ T,
      _root_.MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
      _root_.meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ))

include hfg hT in
theorem deriv_chartRead_eq_value (w : V) {f : T} (hf : f ∈ w.toValuationSubring) :
    deriv (w.chartRead f) (extChartAt 𝓘(ℂ) w w) =
      value w (D ℂ T f) * deriv (w.chartRead w.dCoordFn) (extChartAt 𝓘(ℂ) w w) := by
  have h := ((Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv
    T hfg hT w hf 1).2 w.toValuationSubring.one_mem).self_of_nhds
  rwa [one_smul, Place.readDifferential_apply, Place.chartRead_apply, Place.chartRead_apply,
    extChartAt_to_inv, Place.evalAt_one, one_mul, eq_comm] at h

variable [IsManifold 𝓘(ℂ) ω (Place ℂ T)]

include hfg hT in
theorem InverseBranch.hasDerivAt_evalAt {w : V} {q : ℂ → V} (hq : InverseBranch w.dCoordFn w q)
    {f : T} (hf : f ∈ w.toValuationSubring) :
    HasDerivAt (fun c => (q c).evalAt f) (value w (D ℂ T f)) 0 := by
  let e := extChartAt 𝓘(ℂ) w
  let g := w.chartRead w.dCoordFn
  let r := fun c => (q c).evalAt f
  obtain ⟨ha, hz, hd⟩ := chartRead_simple_zero hT w.ord_dCoordFn
  have he : (r ∘ g) =ᶠ[𝓝 (e w)] w.chartRead f := by
    have hu : Tendsto e.symm (𝓝 (e w)) (𝓝 w) := by
      have ht : ContinuousAt e.symm (e w) := continuousAt_extChartAt_symm w
      simpa only [e, extChartAt_to_inv] using ht.tendsto
    filter_upwards [hu.eventually hq.left_inv] with z h
    change (q ((e.symm z).evalAt w.dCoordFn)).evalAt f = _
    rw [h]
    rfl
  have hr : AnalyticAt ℂ r (g (e w)) := by
    rw [show g (e w) = 0 from hz]
    exact hq.eval_analytic f hf
  have hv := he.deriv_eq
  rw [deriv_comp _ hr.differentiableAt ha.differentiableAt,
    show g (e w) = 0 from hz, deriv_chartRead_eq_value hfg hT w hf] at hv
  have hd' : deriv r 0 = value w (D ℂ T f) := mul_right_cancel₀ hd hv
  exact hd' ▸ (hq.eval_analytic f hf).differentiableAt.hasDerivAt

include hfg hT in
/-- Chain rule along any continuous path with differentiable uniformizer. -/
theorem hasDerivAt_evalAt_of_coord {w : V} {p : ℂ → V} {s d : ℂ}
    (hp : Tendsto p (𝓝 s) (𝓝 w)) (hp₀ : p s = w)
    (hd : HasDerivAt (fun z => (p z).evalAt w.dCoordFn) d s)
    {f : T} (hf : f ∈ w.toValuationSubring) :
    HasDerivAt (fun z => (p z).evalAt f) (value w (D ℂ T f) * d) s := by
  obtain ⟨q, hq⟩ := exists_inverseBranch hT w.ord_dCoordFn
  have hz : (p s).evalAt w.dCoordFn = 0 := by
    rw [hp₀]
    simpa only [hq.center] using hq.right_inv.self_of_nhds
  have hr := InverseBranch.hasDerivAt_evalAt hfg hT hq hf
  apply (hr.comp_of_eq s hd hz.symm).congr_of_eventuallyEq
  filter_upwards [hp.eventually hq.left_inv] with z h
  simp only [Function.comp_apply, h]

end PlaceChart

variable {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
  (e : MeromorphicFunction Y ≃ₐ[ℂ] T)

local notation "E" => analyticToNativePlaceEquiv e

include hfg in
theorem native_deriv (y : Y) {f : T} (hf : f ∈ (E y).toValuationSubring) :
    deriv (fun s => (E ((chartAt ℂ y).symm s)).evalAt f) (chartAt ℂ y y) =
      value (E y) (D ℂ T f) *
        deriv (fun s => (E ((chartAt ℂ y).symm s)).evalAt (E y).dCoordFn) (chartAt ℂ y y) := by
  obtain ⟨_, _, _, _, _, _, hT, hc, hi, _⟩ := native_place_charts e
  have h := deriv_chartRead_eq_value hfg hT (E y) hf
  have hr (f : T) : (E y).chartRead f = fun s => (E ((chartAt ℂ y).symm s)).evalAt f := by
    funext s
    rw [Place.chartRead_apply, hi]
  rwa [hr, hr, hc] at h

include hfg in
theorem native_hasDerivAt_of_coord {y : Y} {p : ℂ → Y} {s d : ℂ}
    (hp : ContinuousAt p s) (hp₀ : p s = y)
    (hd : HasDerivAt (fun z => (E (p z)).evalAt (E y).dCoordFn) d s)
    {f : T} (hf : f ∈ (E y).toValuationSubring) :
    HasDerivAt (fun z => (E (p z)).evalAt f) (value (E y) (D ℂ T f) * d) s := by
  obtain ⟨_, _, _, _, _, _, hT, _, _, hE⟩ := native_place_charts e
  have hp' : Tendsto (E ∘ p) (𝓝 s) (𝓝 (E y)) := by
    rw [← hp₀]
    exact (hE.continuous.continuousAt.comp hp).tendsto
  exact hasDerivAt_evalAt_of_coord hfg hT hp' (congrArg (E) hp₀) hd hf

/-- The uniformizer defines an ordinary analytic parameter in the chart. -/
theorem native_coord_simple (y : Y) :
    let r := fun s => (E ((chartAt ℂ y).symm s)).evalAt (E y).dCoordFn
    AnalyticAt ℂ r (chartAt ℂ y y) ∧ r (chartAt ℂ y y) = 0 ∧ deriv r (chartAt ℂ y y) ≠ 0 := by
  obtain ⟨_, _, _, _, _, _, hT, hc, hi, _⟩ := native_place_charts e
  have h := chartRead_simple_zero hT (E y).ord_dCoordFn
  have hr (f : T) : (E y).chartRead f = fun s => (E ((chartAt ℂ y).symm s)).evalAt f := by
    funext s
    rw [Place.chartRead_apply, hi]
  rwa [hr, hc] at h

variable {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
attribute [local instance] IsCurveOver.instFiniteResidue

theorem evalAt_pullback (φ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (w : V) (f : F) :
    (Place.restrictAlong φ hφ w).evalAt f = w.evalAt (φ f) := by
  exact evalAt_restrictAlong φ hφ w
    ((Place.isRational_iff_deg_eq_one w).mpr (IsCurveOver.deg_eq_one_of_isAlgClosed w))
    ((Place.isRational_iff_deg_eq_one _).mpr (IsCurveOver.deg_eq_one_of_isAlgClosed _)) f

include hfg in
/-- Derivative of a map in coordinates read off the two native places.
Only agreement of the two projections as germs is needed. -/
theorem native_hasDerivAt_projection (φ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral)
    {y : Y} {p : ℂ → Y} {s d : ℂ} (hp : ContinuousAt p s) (hp₀ : p s = y)
    (hd : HasDerivAt (fun z => (E (p z)).evalAt (E y).dCoordFn) d s)
    (q : Y → Place ℂ F)
    (hq : ∀ᶠ z in 𝓝 y, q z = Place.restrictAlong φ hφ (E z)) :
    HasDerivAt (fun z => (q (p z)).evalAt (q y).dCoordFn)
      (value (E y) (Differential.pullbackAlong φ (q y).dCoord) * d) s := by
  have hm : φ (q y).dCoordFn ∈ (E y).toValuationSubring := by
    change (q y).dCoordFn ∈ (Place.restrictAlong φ hφ (E y)).toValuationSubring
    rw [← hq.self_of_nhds]
    exact mem_of_ord_nonneg _ (by rw [Place.ord_dCoordFn]; norm_num)
  rw [Place.dCoord_eq_D_dCoordFn, Differential.pullbackAlong_D]
  apply (native_hasDerivAt_of_coord hfg e hp hp₀ hd hm).congr_of_eventuallyEq
  have ht : Tendsto p (𝓝 s) (𝓝 y) := hp₀ ▸ hp.tendsto
  filter_upwards [ht.eventually hq] with z h
  rw [h, evalAt_pullback]

#print axioms native_hasDerivAt_projection
#print axioms native_coord_simple
#print axioms deriv_chartRead_eq_value
#print axioms InverseBranch.hasDerivAt_evalAt
#print axioms hasDerivAt_evalAt_of_coord
#print axioms native_deriv
#print axioms native_hasDerivAt_of_coord

end
end Paper60.OggPort.Cauchy
