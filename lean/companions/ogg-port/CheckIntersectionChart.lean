import CheckIntersectionCauchy
import CheckAnalyticPicard

/-! # Evaluation in the native and analytic coordinates

The native evaluation at the place of an analytic point is its finite
part. This includes the convention that both are zero at a pole.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort.Cauchy

open TauCeti TauCeti.RiemannSurface OnePoint
open P2MW.S_AlgebraicCurve_exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero.ThirdKindResidueDivisor.Place
open scoped Manifold

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {F : Type} [Field F] [Algebra ℂ F] [AlgebraicCurve.IsCurveOver ℂ F]
  (e : MeromorphicFunction X ≃ₐ[ℂ] F)

/-- Evaluation at an analytic point agrees with evaluation at its place,
including at poles. -/
theorem native_evalAt (x : X) (f : MeromorphicFunction X) :
    (analyticToNativePlaceEquiv e x).evalAt (e f) = f.finitePart x := by
  let v := analyticToNativePlaceEquiv e x
  have hm : e f ∈ v.toValuationSubring ↔ f x ≠ ∞ := by
    change e f ∈ ((MeromorphicFunction.place x).map e).integers ↔ _
    rw [TauCeti.Place.mem_integers_map_iff, e.symm_apply_apply,
      MeromorphicFunction.mem_integers_place_iff]
  by_cases hp : f x = ∞
  · rw [MeromorphicFunction.finitePart_of_eq_infty hp]
    exact dite_eq_right (mt hm.mp (not_not.mpr hp))
  let c := f.finitePart x
  let δ := f - algebraMap ℂ (MeromorphicFunction X) c
  have hδ : e δ = e f - algebraMap ℂ F c := by simp only [δ, map_sub, AlgEquiv.commutes]
  have h0 : v.evalAt (e δ) = 0 := by
    by_cases hz : δ = 0
    · rw [hz, map_zero, evalAt_zero]
    apply evalAt_eq_zero_of_ord_pos v ((map_ne_zero_iff e e.injective).mpr hz)
    rw [analyticToNativePlaceEquiv_ord e x δ, MeromorphicFunction.ord_place_pos_iff hz]
    have h₀ : (algebraMap ℂ (MeromorphicFunction X) c) x = (c : OnePoint ℂ) := by
      rw [MeromorphicFunction.coe_algebraMap]
    exact (MeromorphicFunction.sub_apply_of_eq_coe
      (MeromorphicFunction.coe_finitePart hp).symm h₀).trans (by rw [show (f.finitePart x - c) = 0 from sub_self c])
  have hr := (AlgebraicCurve.Place.isRational_iff_deg_eq_one v).mpr
    (AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed v)
  rw [hδ, sub_eq_add_neg, ← map_neg, evalAt_add_of_mem v hr (hm.mpr hp)
    (v.algebraMap_mem' _), v.evalAt_algebraMap] at h0
  exact sub_eq_zero.mp h0

theorem native_chart_order (x : X) (g : F) (hg : g ≠ 0) :
    let E := analyticToNativePlaceEquiv e
    let r := fun t => (E ((chartAt ℂ x).symm t)).evalAt g
    _root_.MeromorphicAt r (chartAt ℂ x x) ∧
      _root_.meromorphicOrderAt r (chartAt ℂ x x) = ((E x).ord g : WithTop ℤ) := by
  obtain ⟨f, rfl⟩ := e.surjective g
  have hf : f ≠ 0 := fun h => hg (by rw [h, map_zero])
  dsimp only
  simp_rw [native_evalAt, analyticToNativePlaceEquiv_ord, MeromorphicFunction.coe_ord_place x hf,
    MeromorphicFunction.order_apply, RiemannSurface.meromorphicOrderAt_def]
  exact ⟨f.meromorphicAt_finitePart x, rfl⟩

#print axioms native_evalAt
#print axioms native_chart_order

end
end Paper60.OggPort.Cauchy
