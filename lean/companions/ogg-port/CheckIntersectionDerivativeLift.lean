import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-! # A locally unique lift through an unramified projection -/

set_option autoImplicit false
set_option maxHeartbeats 550000

namespace Paper60.OggPort.Cauchy

open Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology

noncomputable section

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- At an unramified point of the first map the incidence locus is locally
the graph of an analytic lift of the second map. -/
theorem exists_chart_lift {a A : Y → X} {q z : Y}
    (ha : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) a) (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A)
    (he : a q = A z) (hu : localMultiplicity a q = 1) :
    let c := chartAt ℂ z
    let w := c z
    ∃ p : ℂ → Y, p w = q ∧ ContinuousAt p w ∧
      AnalyticAt ℂ (fun t => chartAt ℂ q (p t)) w ∧
      a ∘ p =ᶠ[𝓝 w] A ∘ c.symm ∧
      ∀ᶠ t : ℂ × Y in 𝓝 (w, q), a t.2 = A (c.symm t.1) → t.2 = p t.1 := by
  let c := chartAt ℂ z
  let w := c z
  have hc : z ∈ c.source := mem_chart_source ℂ z
  have hl := (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt (.of_forall ha)).mp hu
  let F : Y → Y := hl.localInverse ∘ A
  have hF : F z = q := by
    rw [show F z = hl.localInverse (A z) from rfl, ← he]
    exact hl.localInverse_eventuallyEq_left.eq_of_nhds
  have hA' : Tendsto A (𝓝 z) (𝓝 (a q)) := by rw [he]; exact (hA z).continuousAt
  have hd : ∀ᶠ y in 𝓝 z, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y :=
    (hA'.eventually hl.localInverse_isLocalDiffeomorphAt.eventually).mono
      fun y hy => (hy.mdifferentiableAt one_ne_zero).comp y (hA y)
  have h₀ : (F ∘ c.symm) w = q := by rw [Function.comp_apply, c.left_inv hc, hF]
  refine ⟨F ∘ c.symm, h₀, ?_, ?_, ?_, ?_⟩
  · show Tendsto (F ∘ c.symm) (𝓝 w) (𝓝 ((F ∘ c.symm) w))
    rw [h₀, ← hF]
    exact hd.self_of_nhds.continuousAt.tendsto.comp (c.tendsto_symm hc)
  · exact analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas z)
      (chart_mem_maximalAtlas q) hc (by rw [hF]; exact mem_chart_source ℂ q) hd
  · exact (hA'.comp (c.tendsto_symm hc)).eventually hl.localInverse_eventuallyEq_right
  · filter_upwards [(continuousAt_snd (p := (w,q))).eventually
      hl.localInverse_eventuallyEq_left] with t ht heq
    change t.2 = hl.localInverse (A (c.symm t.1))
    rw [← heq]
    exact ht.symm

#print axioms exists_chart_lift

end
end Paper60.OggPort.Cauchy
