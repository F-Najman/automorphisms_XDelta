import CheckPositiveAtlas

/-! # Splitting chart integrals outside finitely many exceptional values -/

set_option autoImplicit false
namespace Paper60.OggPort.Cauchy.Atlas
open MeasureTheory Set
noncomputable section

variable {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [MeasurableSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [MeasurableSpace Y]
  (a : Atlas X) (B : Finset X)

def part (i : X) : Set X := a.piece i \ (↑B : Set X)

def cut (i : X) : Set ℂ := (chartAt ℂ i) '' a.part B i

theorem cut_sub (i : X) : a.cut B i ⊆ a.coord i := image_mono sdiff_subset

theorem measurable_part [T2Space X] [BorelSpace X] {i : X} (hi : i ∈ a.idx) :
    MeasurableSet (a.part B i) :=
  (a.measurable i hi).diff B.measurableSet

theorem measurable_cut [T2Space X] [BorelSpace X] {i : X} (hi : i ∈ a.idx) :
    MeasurableSet (a.cut B i) :=
  a.measurable_coord_subset hi sdiff_subset (a.measurable_part B hi)

private theorem integral_of_finite_exception {s t e : Set ℂ} {f : ℂ → ℝ}
    (hst : s ⊆ t) (he : e.Finite) (h : ∀ z ∈ t, z ∉ e → z ∈ s) :
    (∫ z in s, f z) = ∫ z in t, f z := by
  apply setIntegral_congr_set
  apply ae_iff.mpr
  refine measure_mono_null (fun z hz => ?_) (he.measure_zero volume)
  by_contra hn
  exact hz ⟨fun hzs => hst hzs, fun hzt => h z hzt hn⟩

/-- The points in the omitted finite set have zero area in each chart. -/
theorem sum_cut {j : X → ℂ → ℂ} {f : X → ℝ} (_hf : Good j f) :
    (∑ i ∈ a.idx, ∫ z in a.cut B i, density j f i z) = a.integrate j f := by
  refine Finset.sum_congr rfl fun i _ =>
    integral_of_finite_exception (a.cut_sub B i) (B.finite_toSet.image (chartAt ℂ i)) ?_
  rintro _ ⟨x, hx, rfl⟩ hn
  exact ⟨x, ⟨hx, fun h => hn ⟨x, h, rfl⟩⟩, rfl⟩

/-- Decompose the source integral over preimages of target pieces.
The exceptional fibres have finite image in the source chart. -/
theorem sum_source [T2Space X] [BorelSpace X] [BorelSpace Y] [CompactSpace Y]
    (b : Atlas Y) (r : Y → X) (hr : Continuous r) (hfib : ∀ x, (r ⁻¹' {x}).Finite)
    {j : Y → ℂ → ℂ} {g : Y → ℝ} (hg : Good j g) {k : Y} (hk : k ∈ b.idx) :
    (∑ i ∈ a.idx, ∫ z in (chartAt ℂ k) '' (b.piece k ∩ r ⁻¹' a.part B i), density j g k z) =
      ∫ z in b.coord k, density j g k z := by
  let S (i : X) := (chartAt ℂ k) '' (b.piece k ∩ r ⁻¹' a.part B i)
  have hsub (i : X) : S i ⊆ b.coord k := image_mono inter_subset_left
  have hm (i : X) (hi : i ∈ a.idx) : MeasurableSet (S i) :=
    b.measurable_coord_subset hk inter_subset_left
      ((b.measurable k hk).inter ((a.measurable_part B hi).preimage hr.measurable))
  have hd : (↑a.idx : Set X).PairwiseDisjoint S := by
    refine pairwiseDisjoint_iff.mpr ?_
    rintro i hi l hl ⟨_, ⟨y, hy, rfl⟩, z, hz, he⟩
    have := (chartAt ℂ k).injOn (b.piece_sub hk hz.1) (b.piece_sub hk hy.1) he
    subst z
    exact (a.unique (r y)).unique ⟨hi, hy.2.1⟩ ⟨hl, hz.2.1⟩
  rw [← integral_biUnion_finset a.idx hm hd
    (fun i _ => (b.integrable hg hk).mono_set (hsub i))]
  have hf : (r ⁻¹' (↑B : Set X)).Finite := by
    refine (B.finite_toSet.biUnion (fun x _ => hfib x)).subset ?_
    exact fun y hy => mem_iUnion.mpr ⟨r y, mem_iUnion.mpr ⟨hy, rfl⟩⟩
  refine integral_of_finite_exception (iUnion₂_subset fun i _ => hsub i)
    (hf.image (chartAt ℂ k)) ?_
  rintro _ ⟨y, hy, rfl⟩ hn
  obtain ⟨i, ⟨hi, hri⟩, _⟩ := a.unique (r y)
  exact mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨hi, y, ⟨hy, hri, fun h => hn ⟨y, h, rfl⟩⟩, rfl⟩⟩

#print axioms cut_sub
#print axioms measurable_part
#print axioms measurable_cut
#print axioms sum_cut
#print axioms sum_source

end
end Paper60.OggPort.Cauchy.Atlas
