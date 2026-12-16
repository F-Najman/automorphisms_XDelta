import CheckPositiveAtlasBasic

/-! # A positive integral on a compact complex curve -/

set_option autoImplicit false
namespace Paper60.OggPort.Cauchy.Atlas
open MeasureTheory Set Filter Topology
noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]

/-- Shrink the chart domains and take a finite subcover. Each point belongs
to the first open set containing it. The first open set meeting a given open
set contains their entire intersection in its assigned piece. -/
theorem exists_atlas (X : Type) [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
    [BorelSpace X] [T2Space X] [CompactSpace X] : Nonempty (Atlas X) := by
  classical
  let : LinearOrder X := linearOrderOfSTO WellOrderingRel
  choose U ho hc hs _ using fun x : X =>
    exists_open_between_and_isCompact_closure isCompact_singleton
      (chartAt ℂ x).open_source (singleton_subset_iff.mpr (mem_chart_source ℂ x))
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, singleton_subset_iff.mp (hc x)⟩)
  let prev (i : X) := ⋃ k ∈ t, ⋃ (_ : k < i), U k
  have hprev (i : X) : IsOpen (prev i) :=
    isOpen_iUnion fun k => isOpen_iUnion fun _ => isOpen_iUnion fun _ => ho k
  have hmin (s : Set X) (hne : s.Nonempty) :
      ∃ i ∈ t, (U i ∩ s).Nonempty ∧ U i ∩ s ⊆ U i \ prev i := by
    let r := t.filter (fun i => (U i ∩ s).Nonempty)
    have hr : r.Nonempty := by
      obtain ⟨x, hx⟩ := hne
      obtain ⟨i, hi⟩ := mem_iUnion.mp (ht (mem_univ x))
      obtain ⟨hit, hxi⟩ := mem_iUnion.mp hi
      exact ⟨i, Finset.mem_filter.mpr ⟨hit, x, hxi, hx⟩⟩
    obtain ⟨i, hi, hle⟩ := Finset.exists_min_image r id hr
    obtain ⟨hit, his⟩ := Finset.mem_filter.mp hi
    refine ⟨i, hit, his, fun x hx => ⟨hx.1, fun h => ?_⟩⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp h
    obtain ⟨hkt, hk⟩ := mem_iUnion.mp hk
    obtain ⟨hki, hxk⟩ := mem_iUnion.mp hk
    exact hki.not_ge (hle k (Finset.mem_filter.mpr ⟨hkt, x, hxk, hx.2⟩))
  refine ⟨⟨t, fun i => U i \ prev i, fun i _ =>
    (ho i).measurableSet.diff (hprev i).measurableSet,
    fun i _ => (closure_mono sdiff_subset).trans (hs i), ?_, ?_⟩⟩
  · intro x
    obtain ⟨i, hi, ⟨y, hy, rfl⟩, hsub⟩ := hmin {x} (singleton_nonempty x)
    have hx := hsub ⟨hy, rfl⟩
    refine ⟨i, ⟨hi, hx⟩, ?_⟩
    rintro k ⟨hk, hky, hprevk⟩
    rcases lt_trichotomy k i with h | h | h
    · exact (hx.2 (mem_iUnion.mpr ⟨k, mem_iUnion.mpr ⟨hk, mem_iUnion.mpr ⟨h, hky⟩⟩⟩)).elim
    · exact h
    · exact (hprevk (mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, mem_iUnion.mpr ⟨h, hy⟩⟩⟩)).elim
  · intro s hop hne
    obtain ⟨i, hi, ⟨x, hx⟩, hsub⟩ := hmin s hne
    exact ⟨i, hi, x, interior_maximal hsub ((ho i).inter hop) hx, hx.2⟩

variable (a : Atlas X) {j : X → ℂ → ℂ} {f g : X → ℝ}

theorem piece_sub {i : X} (hi : i ∈ a.idx) : a.piece i ⊆ (chartAt ℂ i).source :=
  subset_closure.trans (a.sub i hi)

theorem coord_sub {i : X} (hi : i ∈ a.idx) : a.coord i ⊆ (chartAt ℂ i).target :=
  image_subset_iff.mpr fun _ hx => (chartAt ℂ i).map_source (a.piece_sub hi hx)

theorem measurable_coord_subset [BorelSpace X] {i : X} (hi : i ∈ a.idx)
    {s : Set X} (hs : s ⊆ a.piece i) (hm : MeasurableSet s) :
    MeasurableSet ((chartAt ℂ i) '' s) := by
  classical
  let e := chartAt ℂ i
  have ht := e.open_target.measurableSet
  have h := e.symm.continuousOn.measurable_piecewise
    (continuous_const (y := i)).continuousOn ht
  rw [e.image_eq_target_inter_inv_preimage (hs.trans (a.piece_sub hi))]
  convert ht.inter (hm.preimage h) using 1
  ext z
  by_cases hz : z ∈ e.target <;> simp [hz, Set.piecewise]

theorem measurable_coord [BorelSpace X] {i : X} (hi : i ∈ a.idx) :
    MeasurableSet (a.coord i) :=
  a.measurable_coord_subset hi (Subset.refl _) (a.measurable i hi)

variable [CompactSpace X]

theorem integrable (hf : Good j f) {i : X} (hi : i ∈ a.idx) :
    IntegrableOn (density j f i) (a.coord i) := by
  have hk := (isClosed_closure (s := a.piece i)).isCompact.image_of_continuousOn
    ((chartAt ℂ i).continuousOn.mono (a.sub i hi))
  refine (ContinuousOn.integrableOn_compact hk ((hf i).mono ?_)).mono_set
    (image_mono subset_closure)
  exact image_subset_iff.mpr fun _ hx => (chartAt ℂ i).map_source (a.sub i hi hx)

theorem integrate_add (hf : Good j f) (hg : Good j g) :
    a.integrate j (f + g) = a.integrate j f + a.integrate j g := by
  unfold integrate
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [← integral_add (a.integrable hf hi) (a.integrable hg hi)]
  simp only [density, Pi.add_apply, add_mul]

omit [CompactSpace X] in
theorem integrate_smul (c : ℝ) (_hf : Good j f) :
    a.integrate j (c • f) = c * a.integrate j f := by
  unfold integrate
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← integral_const_mul]
  simp only [density, Pi.smul_apply, smul_eq_mul, mul_assoc]

omit [CompactSpace X] [MeasurableSpace X] in
private theorem isOpen_pos (hf : Good j f)
    (hj : ∀ i, ∀ z ∈ (chartAt ℂ i).target, j i z ≠ 0) : IsOpen {x | 0 < f x} := by
  refine isOpen_iff_mem_nhds.mpr fun x hx => ?_
  have hpos : 0 < density j f x (chartAt ℂ x x) := by
    unfold density
    rw [(chartAt ℂ x).left_inv (mem_chart_source ℂ x)]
    exact mul_pos hx (pow_pos (norm_pos_iff.mpr (hj x _ (mem_chart_target ℂ x))) _)
  have hc := ((hf x).continuousAt ((chartAt ℂ x).open_target.mem_nhds
    (mem_chart_target ℂ x))).comp ((chartAt ℂ x).continuousAt (mem_chart_source ℂ x))
  filter_upwards [hc.eventually (lt_mem_nhds hpos),
    (chartAt ℂ x).open_source.mem_nhds (mem_chart_source ℂ x)] with y hy hys
  change 0 < density j f x (chartAt ℂ x y) at hy
  rw [density, (chartAt ℂ x).left_inv hys] at hy
  exact pos_of_mul_pos_left hy (sq_nonneg _)

/-- A positive value gives strictly positive integral. Indeed, one piece has
an interior meeting the positive locus, and its chart image has positive area. -/
theorem integrate_pos (hf : Good j f)
    (hj : ∀ i, ∀ z ∈ (chartAt ℂ i).target, j i z ≠ 0)
    (hn : ∀ x, 0 ≤ f x) (hp : ∃ x, 0 < f x) : 0 < a.integrate j f := by
  have hn' (i : X) (z : ℂ) : 0 ≤ density j f i z := mul_nonneg (hn _) (sq_nonneg _)
  have ho := isOpen_pos hf hj
  obtain ⟨i, hi, hne⟩ := a.meets _ ho hp
  refine Finset.sum_pos' (fun k _ => integral_nonneg (hn' k)) ⟨i, hi, ?_⟩
  apply (setIntegral_pos_iff_support_of_nonneg_ae (Eventually.of_forall (hn' i))
    (a.integrable hf hi)).mpr
  have hsub : interior (a.piece i) ∩ {x | 0 < f x} ⊆ (chartAt ℂ i).source :=
    inter_subset_left.trans (interior_subset.trans (a.piece_sub hi))
  have him := (chartAt ℂ i).isOpen_image_of_subset_source (isOpen_interior.inter ho) hsub
  refine lt_of_lt_of_le (him.measure_pos volume (hne.image _)) (measure_mono ?_)
  rintro _ ⟨x, hx, rfl⟩
  refine ⟨?_, x, interior_subset hx.1, rfl⟩
  have hxs := hsub hx
  rw [Function.mem_support, density, (chartAt ℂ i).left_inv hxs]
  exact (mul_pos hx.2 (pow_pos (norm_pos_iff.mpr (hj i _ ((chartAt ℂ i).map_source hxs))) _)).ne'

#print axioms exists_atlas
#print axioms piece_sub
#print axioms coord_sub
#print axioms measurable_coord_subset
#print axioms measurable_coord
#print axioms integrable
#print axioms integrate_add
#print axioms integrate_smul
#print axioms integrate_pos

end
end Paper60.OggPort.Cauchy.Atlas
