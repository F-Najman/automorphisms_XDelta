import TauCeti.Analysis.Complex.RiemannSurface.LocalMultiplicity

/-! Local ramification of a correspondence with finitely many branches on the upper half-plane. -/

namespace Paper60.MarkedHecke

open Filter Function Set TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology

noncomputable section

private theorem eq_germ_of_frequently_eq {X Y : Type*}
    [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [TopologicalSpace Y] [T2Space Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    {f g : X → Y} {x : X}
    (hf : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f y)
    (hg : ∀ᶠ y in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y)
    (heq : ∃ᶠ y in 𝓝[≠] x, f y = g y) :
    f =ᶠ[𝓝 x] g := by
  have heq' : ∃ᶠ y in 𝓝 x, f y = g y :=
    heq.filter_mono nhdsWithin_le_nhds
  have hx : f x = g x := by
    by_contra hn
    exact heq' ((hf.self_of_nhds.continuousAt.ne_iff_eventually_ne
      hg.self_of_nhds.continuousAt).mp hn)
  let c := chartAt ℂ x
  let d := chartAt ℂ (f x)
  have hc : x ∈ c.source := mem_chart_source ℂ x
  have hd : f x ∈ d.source := mem_chart_source ℂ (f x)
  have hgx : g x ∈ d.source := hx ▸ hd
  have hfa : AnalyticAt ℂ (fun t ↦ d (f (c.symm t))) (c x) :=
    analyticAt_chartAt_comp_comp_chartAt_symm hf
  have hga : AnalyticAt ℂ (fun t ↦ d (g (c.symm t))) (c x) := by
    simpa only [← hx] using analyticAt_chartAt_comp_comp_chartAt_symm hg
  have ht : Tendsto c (𝓝[≠] x) (𝓝[≠] c x) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(c.continuousAt hc).continuousWithinAt.tendsto, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (c.open_source.mem_nhds hc)]
      with y hne hcy
    exact fun hy ↦ hne (Set.mem_singleton_iff.mpr (c.injOn hcy hc hy))
  have hchart : (fun t ↦ d (f (c.symm t))) =ᶠ[𝓝 (c x)] fun t ↦ d (g (c.symm t)) := by
    refine (hfa.eventually_eq_or_eventually_ne hga).resolve_right fun hne ↦ ?_
    have hne' := ht.eventually hne
    apply heq
    filter_upwards [hne', nhdsWithin_le_nhds (c.open_source.mem_nhds hc)] with y hy hcy
    rw [c.left_inv hcy] at hy
    exact fun hy' ↦ hy (congrArg d hy')
  filter_upwards [(c.continuousAt hc).tendsto.eventually hchart, c.open_source.mem_nhds hc,
    hf.self_of_nhds.continuousAt.eventually (d.open_source.mem_nhds hd),
    hg.self_of_nhds.continuousAt.eventually (d.open_source.mem_nhds hgx)] with y h hcy hfy hgy
  exact d.injOn hfy hgy (by simpa only [c.left_inv hcy] using h)

variable {X Y : Type*}
  [TopologicalSpace X] [T2Space X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

/-- If the graph parametrized by `(A, B)`, with `B` locally unramified, has the same first
coordinate and one of finitely many second coordinates over every nearby point of another
parametrized graph, the order of its first projection divides that of the other graph. -/
theorem localMultiplicity_dvd_of_branches {ι : Type*} [Finite ι] {z w : Y}
    [NeBot (𝓝[≠] w)]
    {A B C : Y → X} {D : ι → Y → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (hC : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) C) (hD : ∀ i, MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (D i))
    (hAz : A z = C w) (hBz : localMultiplicity B z = 1)
    (hopen : IsOpenMap A)
    (hgraph : ∀ t s, A t = C s → ∃ i, B t = D i s) :
    localMultiplicity A z ∣ localMultiplicity C w := by
  have hloc := (localMultiplicity_eq_one_iff_isLocalDiffeomorphAt
    (.of_forall hB)).1 hBz
  let F : X → X := A ∘ hloc.localInverse
  have hF : ∀ᶠ y in 𝓝 (B z), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F y :=
    hloc.localInverse_isLocalDiffeomorphAt.eventually.mono
      fun y hy ↦ (hA _).comp y (hy.mdifferentiableAt one_ne_zero)
  have hFB : (F ∘ B) =ᶠ[𝓝 z] A :=
    hloc.localInverse_eventuallyEq_left.mono fun t ht ↦ congrArg A ht
  have hmF : localMultiplicity F (B z) = localMultiplicity A z := by
    rw [← localMultiplicity_congr hFB,
      localMultiplicity_comp_of_eventually_mdifferentiableAt hF (.of_forall hB), hBz, mul_one]
  classical
  have hsep (i : ι) : ∃ U V : Set X, U ∈ 𝓝 (D i w) ∧ V ∈ 𝓝 (B z) ∧
      (D i w ≠ B z → Disjoint U V) := by
    by_cases h : D i w = B z
    · exact ⟨univ, univ, univ_mem, univ_mem, fun hn ↦ (hn h).elim⟩
    · obtain ⟨U, V, hUo, hVo, hU, hV, hdis⟩ := t2_separation h
      exact ⟨U, V, hUo.mem_nhds hU, hVo.mem_nhds hV, fun _ ↦ hdis⟩
  choose U V hU hV hdis using hsep
  have hV' : ∀ᶠ t in 𝓝 z, ∀ i, B t ∈ V i :=
    Filter.eventually_all.mpr fun i ↦ (hB z).continuousAt.eventually (hV i)
  have hUA : A '' {t | F (B t) = A t ∧ ∀ i, B t ∈ V i} ∈ 𝓝 (C w) :=
    hAz ▸ hopen.image_mem_nhds (hFB.and hV')
  have hU' : ∀ᶠ s in 𝓝 w, ∀ i, D i s ∈ U i :=
    Filter.eventually_all.mpr fun i ↦ (hD i w).continuousAt.eventually (hU i)
  have he : ∃ᶠ s in 𝓝[≠] w, ∃ i, D i w = B z ∧ C s = F (D i s) := by
    apply Eventually.frequently
    filter_upwards [nhdsWithin_le_nhds ((hC w).continuousAt.tendsto.eventually hUA),
      nhdsWithin_le_nhds hU'] with s hs hsu
    obtain ⟨t, ⟨ht, htv⟩, hts⟩ := hs
    obtain ⟨i, hi⟩ := hgraph t s hts
    refine ⟨i, ?_, by rw [← hi, ht, hts]⟩
    by_contra hn
    exact Set.disjoint_left.mp (hdis i hn) (hsu i) (hi ▸ htv i)
  have hde : ∃ i, D i w = B z ∧ ∃ᶠ s in 𝓝[≠] w, C s = F (D i s) := by
    obtain ⟨i, hi⟩ := Filter.frequently_exists.mp he
    exact ⟨i, (Classical.choose_spec hi.exists).1, hi.mono fun _ h ↦ h.2⟩
  obtain ⟨i, hiz, hi⟩ := hde
  have hFD : ∀ᶠ s in 𝓝 w, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (F ∘ D i) s := by
    filter_upwards [(hD i w).continuousAt.tendsto.eventually (hiz.symm ▸ hF)] with s hs
    exact hs.comp s (hD i s)
  rw [localMultiplicity_congr (eq_germ_of_frequently_eq (.of_forall hC) hFD hi),
    localMultiplicity_comp_of_eventually_mdifferentiableAt (hiz.symm ▸ hF) (.of_forall (hD i)),
    hiz, hmF]
  exact dvd_mul_right _ _

end

end Paper60.MarkedHecke
