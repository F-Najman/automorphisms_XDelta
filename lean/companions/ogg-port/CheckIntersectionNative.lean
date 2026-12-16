import CheckIntersectionChart
import CheckIntersectionCauchyBranches

/-! # The place charts induced by the analytic function field -/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort.Cauchy

open TauCeti.RiemannSurface AlgebraicCurve
open scoped Manifold ContDiff

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]
  {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  (e : MeromorphicFunction X ≃ₐ[ℂ] F)

local notation "V" => Place ℂ F
local notation "E" => analyticToNativePlaceEquiv e

/-- Place charts compatible with the analytic function field, in the
normalization used by the local interpolation argument. -/
theorem native_place_charts :
    ∃ (_ : TopologicalSpace V) (_ : ChartedSpace ℂ V),
      IsManifold 𝓘(ℂ) ω V ∧ CompactSpace V ∧ T2Space V ∧ ConnectedSpace V ∧
      (∀ t : F, t ≠ 0 → ∀ v : V,
        _root_.MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
        _root_.meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ)) ∧
      (∀ x : X, extChartAt 𝓘(ℂ) (E x) (E x) = chartAt ℂ x x) ∧
      (∀ (x : X) (t : ℂ), (extChartAt 𝓘(ℂ) (E x)).symm t = E ((chartAt ℂ x).symm t)) ∧
      IsHomeomorph E := by
  let : TopologicalSpace V := TopologicalSpace.induced (E).symm inferInstance
  let φ : X ≃ₜ V :=
    { toEquiv := E
      continuous_toFun := by
        apply continuous_induced_rng.mpr
        change Continuous ((E).symm ∘ E)
        rw [Equiv.symm_comp_self]
        exact continuous_id
      continuous_invFun := continuous_induced_dom }
  let : ChartedSpace ℂ V :=
    { atlas := (fun c => φ.symm.toOpenPartialHomeomorph.trans c) '' atlas ℂ X
      chartAt := fun v => φ.symm.toOpenPartialHomeomorph.trans (chartAt ℂ (φ.symm v))
      mem_chart_source := fun v => ⟨Set.mem_univ _, mem_chart_source ℂ (φ.symm v)⟩
      chart_mem_atlas := fun v => ⟨_, chart_mem_atlas ℂ (φ.symm v), rfl⟩ }
  have hc (x : X) : extChartAt 𝓘(ℂ) (E x) (E x) = chartAt ℂ x x := by
    change chartAt ℂ ((E).symm (E x)) ((E).symm (E x)) = _
    rw [Equiv.symm_apply_apply]
  have hi (x : X) (t : ℂ) :
      (extChartAt 𝓘(ℂ) (E x)).symm t = E ((chartAt ℂ x).symm t) := by
    change E ((chartAt ℂ ((E).symm (E x))).symm t) = _
    rw [Equiv.symm_apply_apply]
  refine ⟨inferInstance, inferInstance, ?_, φ.compactSpace, φ.t2Space,
    φ.surjective.connectedSpace φ.continuous, ?_, hc, hi, φ.isHomeomorph⟩
  · have hm : IsManifold 𝓘(ℂ) ω X := IsManifold.of_ne_zero ω one_ne_zero inferInstance
    refine { compatible := ?_ }
    rintro _ _ ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩
    rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm,
      OpenPartialHomeomorph.trans_assoc, ← OpenPartialHomeomorph.trans_assoc
        (φ.symm.toOpenPartialHomeomorph.symm)]
    have hi : φ.symm.toOpenPartialHomeomorph.symm.trans φ.symm.toOpenPartialHomeomorph =
        OpenPartialHomeomorph.refl X := by
      change φ.toOpenPartialHomeomorph.trans φ.symm.toOpenPartialHomeomorph = _
      rw [← Homeomorph.trans_toOpenPartialHomeomorph, Homeomorph.self_trans_symm,
        Homeomorph.refl_toOpenPartialHomeomorph]
    rw [hi, OpenPartialHomeomorph.refl_trans]
    exact hm.compatible ha hb

  · intro t ht v
    obtain ⟨x, rfl⟩ := (E).surjective v
    rw [hc]
    have he : (E x).chartRead t = fun u => (E ((chartAt ℂ x).symm u)).evalAt t := by
      funext u
      change ((extChartAt 𝓘(ℂ) (E x)).symm u).evalAt t = _
      rw [hi]
    rw [he]
    exact native_chart_order e x t ht

#print axioms native_place_charts

end
end Paper60.OggPort.Cauchy
