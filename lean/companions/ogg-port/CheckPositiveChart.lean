import CheckIntersectionDerivative
import CheckIntersectionEvaluationFrame
import Theorems.Thm_AlgebraicCurve_coeffIn_local_calculus
import Theorems.Thm_AlgebraicCurve_Place_continuous_restrictAlong

/-! # Regular differentials in complex charts

The coefficient of a regular differential in a chart is its value in
the uniformizer at the point, multiplied by the derivative of that
uniformizer in the chart. The same factors convert the algebraic
pullback of a coordinate differential to the ordinary complex derivative.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Filter IsManifold
open P2MW.S_AlgebraicCurve_coeffIn_local_calculus
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open P2MW.S_AlgebraicCurve_Differential_correspondence_mem_regularDifferentials.AlgebraicCurve
open scoped Manifold Topology ContDiff

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  (hF : ∀ t : F, t ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
    meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ))

local notation "X" => Place ℂ F

/-- Derivative at `z` of the uniformizer of the place represented by `z`. -/
def chartFactor (x : X) (z : ℂ) : ℂ :=
  deriv (fun s => ((chartAt ℂ x).symm s).evalAt ((chartAt ℂ x).symm z).dCoordFn) z

include hF in
private theorem chartFactor_chain (x : X) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    let w := (chartAt ℂ x).symm z
    chartFactor x z = deriv (w.chartRead w.dCoordFn) (extChartAt 𝓘(ℂ) w w) *
      deriv (extChartAt 𝓘(ℂ) w ∘ (chartAt ℂ x).symm) z := by
  let w := (chartAt ℂ x).symm z
  have hw : w ∈ (extChartAt 𝓘(ℂ) x).source := by
    rw [extChartAt_source]
    exact (chartAt ℂ x).map_target hz
  have hc : extChartAt 𝓘(ℂ) x w = z := (chartAt ℂ x).right_inv hz
  have he := ChartTransition.eventually_read_eq_read_comp x w hw
  have ht := ChartTransition.analyticAt_coordChange x w w hw (mem_extChartAt_source w)
  rw [hc] at he ht
  have ha := (chartRead_simple_zero hF w.ord_dCoordFn).1
  have hr : x.chartRead w.dCoordFn =ᶠ[𝓝 z]
      w.chartRead w.dCoordFn ∘ (extChartAt 𝓘(ℂ) w ∘ (extChartAt 𝓘(ℂ) x).symm) :=
    he.mono fun _ h => h w.dCoordFn
  exact hr.deriv_eq.trans (ha.differentiableAt.hasDerivAt.comp_of_eq z
    ht.differentiableAt.hasDerivAt rfl).deriv

include hF in
theorem chartFactor_ne_zero (x : X) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    chartFactor x z ≠ 0 := by
  let w := (chartAt ℂ x).symm z
  have hw : w ∈ (extChartAt 𝓘(ℂ) x).source := by
    rw [extChartAt_source]
    exact (chartAt ℂ x).map_target hz
  have ht := ChartTransition.deriv_coordChange_ne_zero x w hw
  rw [show extChartAt 𝓘(ℂ) x w = z from (chartAt ℂ x).right_inv hz] at ht
  rw [chartFactor_chain hF x hz]
  exact mul_ne_zero (chartRead_simple_zero hF w.ord_dCoordFn).2.2 ht

include hF in
theorem hasDerivAt_chartFactor (x : X) {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    HasDerivAt (fun s => ((chartAt ℂ x).symm s).evalAt ((chartAt ℂ x).symm z).dCoordFn)
      (chartFactor x z) z :=
  (differentiableAt_of_deriv_ne_zero (chartFactor_ne_zero hF x hz)).hasDerivAt

include hF in
/-- Recover a chart derivative from the derivative of the uniformizer. -/
theorem hasDerivAt_chart_of_coord (x : X) {p : ℂ → X} {z d : ℂ}
    (hp : ContinuousAt p z) (hx : p z ∈ (chartAt ℂ x).source)
    (hd : HasDerivAt (fun s => (p s).evalAt (p z).dCoordFn) d z) :
    HasDerivAt (fun s => chartAt ℂ x (p s)) (d / chartFactor x (chartAt ℂ x (p z))) z := by
  have h := hasDerivAt_chartFactor hF x ((chartAt ℂ x).map_source hx)
  rw [(chartAt ℂ x).left_inv hx] at h
  refine HasDerivAt.of_comp_left (((chartAt ℂ x).continuousAt hx).comp hp) h hd
    (chartFactor_ne_zero hF x ((chartAt ℂ x).map_source hx)) ?_
  filter_upwards [hp.eventually ((chartAt ℂ x).open_source.eventually_mem hx)] with s hs
  simp only [Function.comp_apply, (chartAt ℂ x).left_inv hs]

include hF in
theorem hasDerivAt_chart_transition (y x : X) {z : ℂ} (hz : z ∈ (chartAt ℂ y).target)
    (hx : (chartAt ℂ y).symm z ∈ (chartAt ℂ x).source) :
    HasDerivAt (fun s => chartAt ℂ x ((chartAt ℂ y).symm s))
      (chartFactor y z / chartFactor x (chartAt ℂ x ((chartAt ℂ y).symm z))) z :=
  hasDerivAt_chart_of_coord hF x ((chartAt ℂ y).continuousAt_symm hz) hx
    (hasDerivAt_chartFactor hF y hz)

include hF in
/-- Agreement with the coefficient in the analytic cell calculus. -/
theorem value_mul_chartFactor_eq_coeffIn (x : X) (η : Ω[F⁄ℂ]) {z : ℂ}
    (hz : z ∈ (chartAt ℂ x).target) :
    value ((chartAt ℂ x).symm z) η * chartFactor x z = coeffIn (chartAt ℂ x) η z := by
  rw [chartFactor_chain hF x hz, ← mul_assoc, coeffIn, Place.readDifferential_apply,
    Place.chartRead_apply, extChartAt_to_inv]
  rfl

attribute [local instance] IsCurveOver.instNontrivialKaehler

include hfg hF in
theorem analyticAt_value_mul_chartFactor (x : X) (η : ↥(regularDifferentials ℂ F))
    {z : ℂ} (hz : z ∈ (chartAt ℂ x).target) :
    AnalyticAt ℂ (fun s => value ((chartAt ℂ x).symm s) η * chartFactor x s) z := by
  obtain ⟨t, ht, hfd⟩ := id hfg
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional ht hfd
  let w := (chartAt ℂ x).symm z
  let : w.DCoordGenerates := dCoordGenerates_of_isCurveOver w
  have hw : w ∈ (chartAt ℂ x).source := (chartAt ℂ x).map_target hz
  have hw' : w ∈ (extChartAt 𝓘(ℂ) x).source := by rwa [extChartAt_source]
  have hη : 0 ≤ w.ordDifferential η := ord_nonneg_of_mem w (differentialCoeff_mem η.property w)
  have hc := (chartAt ℂ w).map_source (mem_chart_source ℂ w)
  have hs : (chartAt ℂ w).symm (chartAt ℂ w w) ∈ (chartAt ℂ x).source := by
    rwa [(chartAt ℂ w).left_inv (mem_chart_source ℂ w)]
  have hd := (hasDerivAt_chart_transition hF w x hc hs).deriv
  have hne := hd ▸ (div_ne_zero (chartFactor_ne_zero hF w hc)
    (chartFactor_ne_zero hF x ((chartAt ℂ x).map_source hs)))
  have ha := ChartTransition.analyticAt_coordChange w x w (mem_extChartAt_source w) hw'
  have hu := (CellCoeff.coeff_eq_near hfg hF (chartAt ℂ x) hw ha hne hη).2
  rw [show chartAt ℂ x w = z from (chartAt ℂ x).right_inv hz] at hu
  apply hu.congr
  filter_upwards [(chartAt ℂ x).open_target.eventually_mem hz] with s hs'
  exact (value_mul_chartFactor_eq_coeffIn hF x η hs').symm

include hfg hF in
theorem continuousOn_value_mul_chartFactor (x : X) (η : ↥(regularDifferentials ℂ F)) :
    ContinuousOn (fun s => value ((chartAt ℂ x).symm s) η * chartFactor x s)
      (chartAt ℂ x).target :=
  fun _ hz => (analyticAt_value_mul_chartFactor hfg hF x η hz).continuousAt.continuousWithinAt

variable [CompactSpace (Place ℂ F)]
  {T : Type} [Field T] [Algebra ℂ T] [IsCurveOver ℂ T]
  [TopologicalSpace (Place ℂ T)] [ChartedSpace ℂ (Place ℂ T)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ T)] [T2Space (Place ℂ T)]
  (hT : ∀ t : T, t ≠ 0 → ∀ v : Place ℂ T,
    MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
    meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ))

include hfg hF hT in
/-- In a pair of complex charts the derivative of a finite map is the
pullback coefficient times the quotient of the two uniformizer factors.
This also applies at a ramification point. -/
theorem hasDerivAt_chart_restrictAlong (φ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong ℂ φ) (y : Place ℂ T) (x : X) {z : ℂ} (hz : z ∈ (chartAt ℂ y).target)
    (hx : Place.restrictAlong φ hφ ((chartAt ℂ y).symm z) ∈ (chartAt ℂ x).source) :
    let r := Place.restrictAlong φ hφ
    let w := (chartAt ℂ y).symm z
    HasDerivAt (fun s => chartAt ℂ x (r ((chartAt ℂ y).symm s)))
      (value w (Differential.pullbackAlong φ (r w).dCoord) * chartFactor y z /
        chartFactor x (chartAt ℂ x (r w))) z := by
  let r := Place.restrictAlong φ hφ
  let w := (chartAt ℂ y).symm z
  have hc : Continuous r := Place.continuous_restrictAlong F T hF hT φ hφ
  have hy := (chartAt ℂ y).continuousAt_symm hz
  have hm : φ (r w).dCoordFn ∈ w.toValuationSubring := by
    change (r w).dCoordFn ∈ (r w).toValuationSubring
    exact mem_of_ord_nonneg _ (by rw [Place.ord_dCoordFn]; norm_num)
  have hfg' := Differential.CorrespondenceRegular.hfg_along φ hfφ hfg
  apply hasDerivAt_chart_of_coord hF x (hc.continuousAt.comp hy) hx
  rw [Place.dCoord_eq_D_dCoordFn, Differential.pullbackAlong_D]
  apply (hasDerivAt_evalAt_of_coord hfg' hT hy.tendsto rfl
    (hasDerivAt_chartFactor hT y hz) hm).congr_of_eventuallyEq
  exact Eventually.of_forall fun s => evalAt_pullback φ hφ ((chartAt ℂ y).symm s) (r w).dCoordFn

#print axioms chartFactor_ne_zero
#print axioms hasDerivAt_chart_transition
#print axioms value_mul_chartFactor_eq_coeffIn
#print axioms analyticAt_value_mul_chartFactor
#print axioms continuousOn_value_mul_chartFactor
#print axioms Place.continuous_restrictAlong
#print axioms hasDerivAt_chart_restrictAlong

#print axioms hasDerivAt_chartFactor
#print axioms hasDerivAt_chart_of_coord

end
end Paper60.OggPort.Cauchy
