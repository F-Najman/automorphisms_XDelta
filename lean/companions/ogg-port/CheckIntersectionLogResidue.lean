import CheckIntersectionLogBranches

/-! # The sum of the two local Cauchy residues

For the two finite holomorphic correspondences, take both moving Cauchy
sums in the same parameter chart. Their residues add to the local order
of the intersection, including at the ramification points of any of the
four projections.
-/
set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Paper60.OggPort
open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology
noncomputable section

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]

omit [IsManifold 𝓘(ℂ) 1 Z] in
private theorem avoid_chart (z : Z) {S : Set Z} (hS : S.Finite) :
    ∀ᶠ t in 𝓝[≠] (chartAt ℂ z z), (chartAt ℂ z).symm t ∉ S := by
  let c := chartAt ℂ z
  have hc := c.map_source (mem_chart_source ℂ z)
  have he : (c '' S \ {c z})ᶜ ∈ 𝓝 (c z) :=
    ((hS.image c).sdiff (t := {c z})).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [mem_nhdsWithin_of_mem_nhds he, eventually_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (c.open_target.mem_nhds hc)] with t ht ht' hct
  exact fun h => ht ⟨⟨c.symm t, h, c.right_inv hct⟩, ht'⟩

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [IsManifold 𝓘(ℂ) 1 Z] in
private theorem avoid_finite (A : FiniteHolomorphicMap Z X) (z : Z)
    {S : Set X} (hS : S.Finite) :
    ∀ᶠ t in 𝓝[≠] (chartAt ℂ z z), A ((chartAt ℂ z).symm t) ∉ S :=
  avoid_chart z (hS.preimage' (fun y _ => A.finite_fiber y))

omit [IsManifold 𝓘(ℂ) 1 X] [T2Space X] [IsManifold 𝓘(ℂ) 1 Z] in
private theorem tendsto_chart_path (A : FiniteHolomorphicMap Z X) (z : Z) :
    Tendsto (fun t => A ((chartAt ℂ z).symm t)) (𝓝 (chartAt ℂ z z)) (𝓝 (A z)) :=
  (A.holomorphic z).continuousAt.tendsto.comp
    ((chartAt ℂ z).tendsto_symm (mem_chart_source ℂ z))

variable [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y] [CompactSpace Z]
variable (a b : FiniteHolomorphicMap Y X) (A B : FiniteHolomorphicMap Z X) (z : Z)

omit [IsManifold 𝓘(ℂ) 1 Y] [IsManifold 𝓘(ℂ) 1 Z] [T2Space Y] [PreconnectedSpace X] [CompactSpace Y] [CompactSpace Z] in
private theorem eventually_separating :
    let c := chartAt ℂ z
    let d := chartAt ℂ (B z)
    let g := incidenceCoordinate a b (A z) (B z)
    ∀ᶠ t in 𝓝 (c z), let x := B (c.symm t)
      x ∈ d.source ∧ g =ᶠ[𝓝 x] d ∧ ∀ w, g w = g x ↔ w = x := by
  let d := chartAt ℂ (B z)
  have h := (incidenceCoordinate_spec a b (A z) (B z)).2
  let g := incidenceCoordinate a b (A z) (B z)
  suffices hh : ∀ᶠ x in 𝓝 (B z), x ∈ d.source ∧ g =ᶠ[𝓝 x] d ∧ ∀ w, g w = g x ↔ w = x from
    (tendsto_chart_path B z).eventually hh
  filter_upwards [h, eventually_eventually_nhds.mpr h,
    d.open_source.mem_nhds (mem_chart_source ℂ (B z))] with x hx hx' hd
  refine ⟨hd, hx'.mono fun _ ht => ht.1, fun w => ?_⟩
  unfold g
  rw [hx.1]
  exact hx.2 w

omit [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [IsManifold 𝓘(ℂ) 1 Z] [PreconnectedSpace X] [CompactSpace Z] in
private theorem eventually_fiber_holomorphic :
    let c := chartAt ℂ z
    let g := incidenceCoordinate a b (A z) (B z)
    ∀ᶠ t in 𝓝 (c z), ∀ q, a q = A (c.symm t) →
      ∀ᶠ r in 𝓝 (b q), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g r := by
  let g := incidenceCoordinate a b (A z) (B z)
  have ho : ∀ᶠ x in 𝓝 (A z), ∀ q ∈ a ⁻¹' {x},
      ∀ᶠ r in 𝓝 (b q), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g r := by
    refine a.holomorphic.continuous.isClosedMap.eventually_nhds_fiber _ ?_
    intro q hq
    exact (b.holomorphic q).continuousAt.eventually (eventually_eventually_nhds.mpr
      ((incidenceCoordinate_spec a b (A z) (B z)).1 _ ⟨q,hq,rfl⟩))
  exact (tendsto_chart_path A z).eventually ho

omit [T2Space X] [T2Space Y] [CompactSpace X] [PreconnectedSpace X] in
private theorem regular_chart_path :
    let c := chartAt ℂ z
    let d := chartAt ℂ (A z)
    let H := fun t => A (c.symm t)
    ∀ᶠ t in 𝓝 (c z), ContinuousAt H t ∧ AnalyticAt ℂ (d ∘ H) t ∧
      (t ≠ c z → H t ∉ a.branchValues ∧ deriv (d ∘ H) t ≠ 0) := by
  let c := chartAt ℂ z
  let d := chartAt ℂ (A z)
  let H := fun t => A (c.symm t)
  have hc := c.map_source (mem_chart_source ℂ z)
  have hne := avoid_finite A z (a.finite_branchValues.union A.finite_branchValues)
  filter_upwards [c.open_target.mem_nhds hc, eventually_nhdsWithin_iff.mp hne,
    (tendsto_chart_path A z).eventually (d.open_source.mem_nhds (mem_chart_source ℂ _))]
    with t ht ht' hd
  have hs := c.map_target ht
  have han : AnalyticAt ℂ (d ∘ H) (c (c.symm t)) :=
    analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas z)
      (chart_mem_maximalAtlas (A z)) hs hd (.of_forall A.holomorphic)
  rw [c.right_inv ht] at han
  refine ⟨(A.holomorphic.continuous.continuousAt.comp (c.symm.continuousAt ht)), han, ?_⟩
  intro hn
  have h : H t ∉ a.branchValues ∪ A.branchValues := ht' hn
  refine ⟨fun h' => h (.inl h'), ?_⟩
  have h' : H t ∉ A.branchValues := fun hu => h (.inr hu)
  have hm := (A.notMem_branchValues_iff _).mp h' (c.symm t) rfl
  have hd' := deriv_chart_ne_zero A.holomorphic hm (chart_mem_maximalAtlas z)
    (chart_mem_maximalAtlas (A z)) hs hd
  rw [c.right_inv ht] at hd'
  exact hd'

omit [T2Space Y] [IsManifold 𝓘(ℂ) 1 Z] [PreconnectedSpace X] [CompactSpace Y] [CompactSpace Z] in
private theorem equation_zero_iff {x y : ℂ}
    (hs : ∀ w, incidenceCoordinate a b (A z) (B z) w =
      incidenceCoordinate a b (A z) (B z) (B ((chartAt ℂ z).symm y)) ↔
      w = B ((chartAt ℂ z).symm y)) :
    incidenceEquation a b A B z (x,y) = 0 ↔
      ∃ q, a q = A ((chartAt ℂ z).symm x) ∧ b q = B ((chartAt ℂ z).symm y) := by
  simp only [incidenceEquation, Multiset.prod_map_sub_eq_zero_iff, Multiset.mem_map,
    mem_fiberMultiset (a.finite_fiber _), localMultiplicity_pos a, and_true, comp_apply, hs]

theorem incidenceEquation_slice_order :
    let w := chartAt ℂ z z
    let P := incidenceEquation a b A B z
    let Q := incidenceEquation b a B A z
    ∀ᶠ p : ℂ × ℂ in 𝓝 (w,w), p.1 ≠ w →
      ∃ n : ℤ, meromorphicOrderAt (fun x => P (x,p.1)) p.2 = n ∧
        meromorphicOrderAt (fun x => Q (p.1,x)) p.2 = n := by
  let c := chartAt ℂ z
  let w := c z
  let H := fun t => A (c.symm t)
  let K := fun t => B (c.symm t)
  let g := incidenceCoordinate a b (A z) (B z)
  let k := incidenceCoordinate b a (B z) (A z)
  let d := chartAt ℂ (A z)
  let P := incidenceEquation a b A B z
  let Q := incidenceEquation b a B A z
  have hp := analyticAt_incidenceEquation a b A.holomorphic B.holomorphic z
  have hq := analyticAt_incidenceEquation b a B.holomorphic A.holomorphic z
  have hy : ∀ᶠ y in 𝓝 w, y ≠ w → K y ∉ b.branchValues ∪ b '' (a ⁻¹' {H w}) :=
    eventually_nhdsWithin_iff.mp
      (avoid_finite B z (b.finite_branchValues.union ((a.finite_fiber _).image b)))
  have ht : Tendsto Prod.fst (𝓝 (w,w)) (𝓝 w) := continuousAt_fst
  have ht' : Tendsto Prod.snd (𝓝 (w,w)) (𝓝 w) := continuousAt_snd
  have hs : Tendsto Prod.swap (𝓝 (w,w)) (𝓝 (w,w)) := continuous_swap.continuousAt
  filter_upwards [ht.eventually hy, ht.eventually (eventually_separating a b A B z),
    ht'.eventually (eventually_separating b a B A z),
    ht'.eventually (eventually_fiber_holomorphic a b A B z),
    ht'.eventually (regular_chart_path a A z), hs.eventually hp.eventually_analyticAt,
    hq.eventually_analyticAt] with p hy' hb ha hg hr hp' hq'
  obtain ⟨y,x⟩ := p
  intro hn
  have h₀ := hy' hn
  by_cases hx : x = w
  · have hnx : P (x,y) ≠ 0 := by
      intro hzero
      obtain ⟨q,h₁,h₂⟩ := (equation_zero_iff a b A B z hb.2.2).mp hzero
      exact h₀ (.inr ⟨q, by rw [← hx]; exact h₁, h₂⟩)
    have hny : Q (y,x) ≠ 0 := by
      intro hzero
      obtain ⟨q,h₁,h₂⟩ := (equation_zero_iff b a B A z ha.2.2).mp hzero
      exact h₀ (.inr ⟨q, by rw [← hx]; exact h₂, h₁⟩)
    have hu : AnalyticAt ℂ (fun t => (t,y)) x := analyticAt_id.prod analyticAt_const
    have hv : AnalyticAt ℂ (fun t => (y,t)) x := analyticAt_const.prod analyticAt_id
    have hu' : AnalyticAt ℂ (fun t => P (t,y)) x := hp'.comp_of_eq hu rfl
    have hv' : AnalyticAt ℂ (fun t => Q (y,t)) x := hq'.comp_of_eq hv rfl
    refine ⟨0, ?_, ?_⟩
    · rw [hu'.meromorphicOrderAt_eq, hu'.analyticOrderAt_eq_zero.mpr hnx]; simp
    · rw [hv'.meromorphicOrderAt_eq, hv'.analyticOrderAt_eq_zero.mpr hny]; simp
  obtain ⟨hct,han,hd⟩ := hr
  obtain ⟨hax, hd'⟩ := hd hx
  have hby : K y ∉ b.branchValues := fun hu => h₀ (.inl hu)
  have he : (d ∘ H) =ᶠ[𝓝 x] (k ∘ H) := hct.eventually ha.2.1.symm
  have hk : AnalyticAt ℂ (k ∘ H) x := han.congr he
  have hk' : deriv (k ∘ H) x ≠ 0 := he.deriv_eq ▸ hd'
  refine ⟨({q | a q = H x ∧ b q = K y}.ncard : ℤ), ?_, ?_⟩
  · simp only [incidenceEquation, Multiset.map_map, comp_def]
    exact order_moving_fiber a b (H := H) hct (chart_mem_maximalAtlas (A z)) ha.1
      han hd' hg (K y) (chart_mem_maximalAtlas (B z)) hb.1 hb.2.1 hb.2.2 hax hby
  · simp only [incidenceEquation, Multiset.map_map, comp_def]
    exact order_fixed_fiber a b (H := H) (g := k) hk hk' ha.2.2 (K y) hby

#print axioms incidenceEquation_slice_order

theorem incidenceEquation_partial_order_nonneg
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z) :
    0 ≤ meromorphicOrderAt (diagonalLogPartial (incidenceEquation a b A B z) (1,0) -
      diagonalLogPartial (incidenceEquation b a B A z) (0,1)) (chartAt ℂ z z) := by
  let c := chartAt ℂ z
  let w := c z
  let H := fun t => A (c.symm t)
  let K := fun t => B (c.symm t)
  have he : ∀ᶠ p : ℂ × ℂ in 𝓝 (w,w),
      (incidenceEquation a b A B z p = 0 ↔ ∃ q, a q = H p.1 ∧ b q = K p.2) ∧
      (incidenceEquation b a B A z p.swap = 0 ↔ ∃ q, a q = H p.1 ∧ b q = K p.2) := by
    have ht : Tendsto Prod.fst (𝓝 (w,w)) (𝓝 w) := continuousAt_fst
    have ht' : Tendsto Prod.snd (𝓝 (w,w)) (𝓝 w) := continuousAt_snd
    filter_upwards [ht.eventually (eventually_separating b a B A z),
      ht'.eventually (eventually_separating a b A B z)] with p hx hy
    refine ⟨equation_zero_iff a b A B z hy.2.2, ?_⟩
    exact (equation_zero_iff b a B A z hx.2.2).trans (exists_congr fun _ => and_comm)
  apply order_diagonalLogPartial_swap_nonneg (analyticAt_incidenceEquation a b A.holomorphic B.holomorphic z)
    (analyticAt_incidenceEquation b a B.holomorphic A.holomorphic z) _ _
    (incidenceEquation_slice_order a b A B z)
  · have ht : Tendsto (fun x => (x,w)) (𝓝[≠] w) (𝓝 (w,w)) :=
      (tendsto_id.prodMk_nhds tendsto_const_nhds).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually he, avoid_finite A z ((b.finite_fiber (K w)).image a)]
      with x hx hne
    have hm : ¬ ∃ q, a q = H x ∧ b q = K w := by
      rintro ⟨q,h₁,h₂⟩
      exact hne ⟨q,h₂,h₁⟩
    exact ⟨mt hx.1.mp hm, mt hx.2.mp hm⟩
  · have ht : Tendsto (fun x => (x,x)) (𝓝[≠] w) (𝓝 (w,w)) :=
      (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
    filter_upwards [ht.eventually he, avoid_chart z hfin] with x hx hne
    exact ⟨mt hx.1.mp hne, mt hx.2.mp hne⟩

theorem incidenceEquation_partial_residue_swap
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z) :
    Contour.residue (diagonalLogPartial (incidenceEquation a b A B z) (1,0)) (chartAt ℂ z z) =
      Contour.residue (diagonalLogPartial (incidenceEquation b a B A z) (0,1)) (chartAt ℂ z z) := by
  rw [← sub_eq_zero, ← Contour.residue_sub
    (diagonalLogPartial_meromorphicAt (analyticAt_incidenceEquation a b A.holomorphic B.holomorphic z) _)
    (diagonalLogPartial_meromorphicAt (analyticAt_incidenceEquation b a B.holomorphic A.holomorphic z) _)]
  exact Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
    (incidenceEquation_partial_order_nonneg a b A B hfin z)

#print axioms incidenceEquation_partial_order_nonneg
omit [CompactSpace Z] in
theorem incidenceCauchySum_meromorphicAt
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z) :
    _root_.MeromorphicAt (incidenceCauchySum a b A B z) (chartAt ℂ z z) := by
  have he := incidenceLog_split a b A.holomorphic B.holomorphic hfin z
  exact (MeromorphicAt.meromorphicAt_congr (he.mono fun _ h => h.1)).mp
    (diagonalLogPartial_meromorphicAt
      (analyticAt_incidenceEquation a b A.holomorphic B.holomorphic z) (0,1))

/-- The two sums of simple Cauchy kernels recover the local intersection
order. Individual terms may ramify, and no local choice of sheets at the
point of intersection is needed. -/
theorem incidenceCauchySum_residue_add
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z) :
    Contour.residue (incidenceCauchySum a b A B z) (chartAt ℂ z z) +
      Contour.residue (incidenceCauchySum b a B A z) (chartAt ℂ z z) =
        (localIntersectionMultiplicity a b A B z : ℂ) := by
  let w := chartAt ℂ z z
  let P := incidenceEquation a b A B z
  let Q := incidenceEquation b a B A z
  have hr : {t | ∃ y, b y = B t ∧ a y = A t}.Finite :=
    hfin.subset fun _ ⟨y,hb,ha⟩ => ⟨y,ha,hb⟩
  have h₁ := incidenceLog_split a b A.holomorphic B.holomorphic hfin z
  have h₂ := incidenceLog_split b a B.holomorphic A.holomorphic hr z
  have he : incidenceLog a b A B z =ᶠ[𝓝[≠] w]
      (diagonalLogPartial P (1,0) + incidenceCauchySum a b A B z) :=
    h₁.mono fun _ h => h.2
  have he' : diagonalLogPartial Q (0,1) =ᶠ[𝓝[≠] w] incidenceCauchySum b a B A z :=
    h₂.mono fun _ h => h.1
  rw [← incidenceLog_residue a b A.holomorphic B.holomorphic hfin z,
    Contour.residue_congr_nhdsNE he, Contour.residue_add
      (diagonalLogPartial_meromorphicAt
        (analyticAt_incidenceEquation a b A.holomorphic B.holomorphic z) _)
      (incidenceCauchySum_meromorphicAt a b A B hfin z),
    incidenceEquation_partial_residue_swap a b A B hfin z,
    Contour.residue_congr_nhdsNE he', add_comm]

#print axioms incidenceEquation_partial_residue_swap
#print axioms incidenceCauchySum_meromorphicAt
#print axioms incidenceCauchySum_residue_add
end
end Paper60.OggPort
