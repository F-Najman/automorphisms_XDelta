import CheckIntersectionSheet

/-! # Gluing the regularized kernels on a finite fibre

The analytic numerators on distinct sheets can be chosen independently.
Separate the points of the central fibre, then use the corresponding
choice throughout each neighbourhood. This preserves the local analytic
germs, including those at ramified points.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000

namespace Paper60.OggPort.Cauchy

open Function Set Filter TauCeti.RiemannSurface
open scoped Manifold Topology

noncomputable section

private theorem glue_germs {Y T : Type} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
    [Nonempty T] {S : Set Y} (hS : S.Finite) (P : Y → (Y → T) → Prop)
    (h : ∀ q ∈ S, ∃ f, P q f) :
    ∃ G : Y → T, ∀ q ∈ S, ∃ f, P q f ∧ G =ᶠ[𝓝 q] f := by
  classical
  induction S, hS using Set.Finite.induction_on with
  | empty => exact ⟨fun _ => Classical.arbitrary _, by simp⟩
  | @insert q S hq hS ih =>
    obtain ⟨f,hf⟩ := h q (mem_insert _ _)
    obtain ⟨G,hG⟩ := ih (fun y hy => h y (mem_insert_of_mem _ hy))
    obtain ⟨U,hU,hcl,hsub⟩ := exists_mem_nhds_isClosed_subset (hS.isClosed.isOpen_compl.mem_nhds hq)
    refine ⟨fun y => if y ∈ U then f y else G y, ?_⟩
    intro y hy
    rcases mem_insert_iff.mp hy with rfl | hy
    · refine ⟨f,hf,?_⟩
      filter_upwards [hU] with x hx using ite_eq_left hx
    · obtain ⟨g,hg,hge⟩ := hG y hy
      have hyn : y ∉ U := fun hmem => hsub hmem hy
      refine ⟨g,hg,?_⟩
      filter_upwards [hcl.isOpen_compl.mem_nhds hyn,hge] with x hx he
      exact (ite_eq_right hx).trans he

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [CompactSpace Y]

omit [ConnectedSpace X] [IsManifold 𝓘(ℂ) 1 Y] in
theorem HasKernelExpansion.of_sheets {a b A B : FiniteHolomorphicMap Y X}
    {ω : OneForm Y} {R : Y →₀ ℂ}
    (h : ∀ z, let c := chartAt ℂ z
      ∃ (K : ℂ → Y → ℂ) (r : Y → ℂ),
        ω.coeff c =ᶠ[𝓝[≠] (c z)] (fun t => ((fiberMultiset a (A (c.symm t))).map (K t)).sum) ∧
        R z = ((fiberMultiset a (A z)).map r).sum ∧
        ∀ q, a q = A z → HasSheetExpansion a b A B z q K (r q)) :
    HasKernelExpansion a b A B ω R := by
  intro z
  let c := chartAt ℂ z
  let w := c z
  let g := incidenceCoordinate a b (A z) (B z)
  let v := fun s => g (B (c.symm s))
  obtain ⟨K,r,hK,hR,hq⟩ := h z
  let P := fun (q : Y) (F : Y → ℂ → ℂ) =>
    F q w = r q ∧
    AnalyticAt ℂ (fun p : ℂ × ℂ => F ((chartAt ℂ q).symm p.2) p.1) (w,chartAt ℂ q q) ∧
    ∀ᶠ p : ℂ × Y in 𝓝 (w,q), p.1 ≠ w → a p.2 = A (c.symm p.1) →
      K p.1 p.2 = deriv v p.1 / (v p.1 - g (b p.2)) + (p.1-w)⁻¹ * F p.2 p.1
  obtain ⟨G,hG⟩ := glue_germs (a.finite_fiber (A z)) P (by
    intro q hy
    obtain ⟨H,hH⟩ := hq q hy
    exact ⟨fun y t => H t y,hH⟩)
  refine ⟨K,fun t y => G y t,hK,?_,?_⟩
  · rw [hR]
    congr 1
    apply Multiset.map_congr rfl
    intro q hy
    obtain ⟨F,hF,he⟩ := hG q ((mem_fiberMultiset (a.finite_fiber _)).mp hy).1
    exact hF.1.symm.trans (congrFun he.self_of_nhds.symm w)
  · intro q hy
    obtain ⟨F,⟨_,hF,hFe⟩,he⟩ := hG q hy
    constructor
    · apply hF.congr
      have ht : Tendsto (fun p : ℂ × ℂ => (chartAt ℂ q).symm p.2) (𝓝 (w,chartAt ℂ q q)) (𝓝 q) :=
        ((chartAt ℂ q).tendsto_symm (mem_chart_source ℂ q)).comp continuousAt_snd
      filter_upwards [ht.eventually he] with p hp using congrFun hp.symm p.1
    · filter_upwards [hFe,(continuousAt_snd (p := (w,q))).eventually he] with p hp hp'
      intro hn ha
      rw [hp hn ha, hp']

#print axioms HasKernelExpansion.of_sheets

end
end Paper60.OggPort.Cauchy
