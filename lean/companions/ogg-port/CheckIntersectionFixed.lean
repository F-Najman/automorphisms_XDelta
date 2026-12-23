import CheckIntersectionSheet
import CheckIntersectionCauchyChangeBase

/-! # The fixed simple pole and its pullback by a ramified map -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1700000

namespace Paper60.OggPort.Cauchy

open Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology Classical ENat

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  {F : Type} [Field F] [Algebra ℂ F] [AlgebraicCurve.IsCurveOver ℂ F]
  (e : MeromorphicFunction X ≃ₐ[ℂ] F)

local notation "E" => analyticToNativePlaceEquiv e

/-- Evaluation of a native rational parameter along a holomorphic map. -/
theorem analyticAt_native_param {z : Y} {r : Y → X}
    (hr : MDiff r) {h : F} (hh : (E (r z)).ord h = 1) :
    AnalyticAt ℂ (fun t => (E (r ((chartAt ℂ z).symm t))).evalAt h) (chartAt ℂ z z) := by
  obtain ⟨_, _, _, _, _, _, hF, hc, hi, _⟩ := native_place_charts e
  have ha := (chartRead_simple_zero hF hh).1
  let c := chartAt ℂ z
  let d := chartAt ℂ (r z)
  have hz : z ∈ c.source := mem_chart_source ℂ z
  have hd : r z ∈ d.source := mem_chart_source ℂ (r z)
  have hp : AnalyticAt ℂ (fun t => d (r (c.symm t))) (c z) :=
    analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall hr)
  rw [hc] at ha
  apply (ha.comp_of_eq hp (by rw [c.left_inv hz])).congr
  have ht := (hr z).continuousAt.tendsto.comp (c.tendsto_symm hz)
  filter_upwards [ht.eventually (d.open_source.mem_nhds hd)] with t ht'
  change (E (r z)).chartRead h (d (r (c.symm t))) = _
  rw [AlgebraicCurve.Place.chartRead_apply, hi, d.left_inv (show r (c.symm t) ∈ d.source from ht')]

/-- The order of the pulled back parameter is the ramification index. -/
theorem native_param_order (B : FiniteHolomorphicMap Y X) (z : Y) :
    let c := chartAt ℂ z
    let u := fun t => (E (B (c.symm t))).evalAt (E (B z)).dCoordFn
    (localMultiplicity B z : ℕ∞) = analyticOrderAt u (c z) := by
  intro c u
  let d := chartAt ℂ (B z)
  let r := fun t => d (B (c.symm t))
  let v := fun t => (E (d.symm t)).evalAt (E (B z)).dCoordFn
  have hz : z ∈ c.source := mem_chart_source ℂ z
  have hd : B z ∈ d.source := mem_chart_source ℂ (B z)
  have ha : AnalyticAt ℂ r (c z) :=
    analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall B.holomorphic)
  have hr : r (c z) = d (B z) := by simp [r,c.left_inv hz]
  have hv : AnalyticAt ℂ v (d (B z)) ∧ v (d (B z)) = 0 ∧ deriv v (d (B z)) ≠ 0 :=
    native_coord_simple e (B z)
  have he : u =ᶠ[𝓝 (c z)] v ∘ r := by
    have ht := (B.holomorphic z).continuousAt.tendsto.comp (c.tendsto_symm hz)
    filter_upwards [ht.eventually (d.open_source.mem_nhds hd)] with t ht'
    simp only [u, v, r, Function.comp_apply, d.left_inv (show B (c.symm t) ∈ d.source from ht')]
  have ha' : AnalyticAt ℂ v (r (c z)) := hr.symm ▸ hv.1
  rw [analyticOrderAt_congr he, ha'.analyticOrderAt_comp ha, hr]
  have h₁ := hv.1.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hv.2.2
  simp only [hv.2.1, sub_zero] at h₁
  rw [h₁, one_mul, localMultiplicity_eq_analyticOrderNatAt (chart_mem_maximalAtlas z)
    (chart_mem_maximalAtlas (B z)) hz hd (.of_forall B.holomorphic)]
  apply Nat.cast_analyticOrderNatAt
  intro htop
  apply not_eventuallyConst_chartAt_comp_comp_chartAt_symm
    (.of_forall B.holomorphic) (B.not_eventuallyConst z)
  rw [eventuallyConst_iff_analyticOrderAt_sub_eq_top]
  simpa only [Function.comp_apply, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)] using htop

theorem logDeriv_native_param (B : FiniteHolomorphicMap Y X) (z : Y) :
    let c := chartAt ℂ z
    let u := fun t => (E (B (c.symm t))).evalAt (E (B z)).dCoordFn
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H (c z) ∧ ∀ᶠ t in 𝓝[≠] (c z),
      deriv u t / u t = (localMultiplicity B z : ℂ) * (t - c z)⁻¹ + H t := by
  intro c u
  have ha := analyticAt_native_param e B.holomorphic (E (B z)).ord_dCoordFn
  have he : _root_.meromorphicOrderAt u (c z) = ((localMultiplicity B z : ℤ) : WithTop ℤ) := by
    rw [ha.meromorphicOrderAt_eq, ← native_param_order e B z]
    simp
  obtain ⟨g, hg, hg₀, h⟩ := Contour.logDeriv_eventuallyEq_principalPart ha.meromorphicAt he
  refine ⟨logDeriv g, hg.logDeriv hg₀, ?_⟩
  filter_upwards [h] with t ht
  simpa only [logDeriv_apply, Int.cast_natCast] using ht

#print axioms analyticAt_native_param
#print axioms native_param_order
#print axioms logDeriv_native_param

end
end Paper60.OggPort.Cauchy
