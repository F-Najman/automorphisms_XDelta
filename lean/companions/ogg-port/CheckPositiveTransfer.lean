import CheckPositivePatch
import CheckPositiveAtlasSplit

/-! # Integration along finite maps

The sums of the patch integrals are finite. A source point appears once
because each atlas is a partition. Branch fibres have measure zero.
-/

noncomputable section
namespace Paper60.OggPort.Cauchy

open Filter Set Topology MeasureTheory
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 1500000

private theorem sum_fibre {Y : Type} [TopologicalSpace Y] [ChartedSpace ℂ Y]
    [MeasurableSpace Y] (b : Atlas Y) (s : Finset Y) (A : Y → ℝ) :
    (∑ y ∈ b.idx, ∑ w ∈ s.filter (· ∈ b.piece y), A w) = ∑ w ∈ s, A w := by
  simp_rw [Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => ?_
  obtain ⟨y, ⟨hy, hwy⟩, hu⟩ := b.unique w
  rw [Finset.sum_eq_single_of_mem y hy, ite_eq_left hwy]
  exact fun z hz hne => ite_eq_right fun hwz => hne (hu z ⟨hz, hwz⟩)

/-- The transfer identity, with no choice of labels for local inverse branches. -/
theorem atlasTransfer : AtlasTransfer := by
  intro X Y _ _ _ _ _ _ _ _ _ _ _ _ a b jX jY r J B fib hr hfib hjX hjY hn hd F G A hF hG he hG'
  have hf (x : X) : (r ⁻¹' {x}).Finite := by
    exact (fib x).finite_toSet.subset fun w hw => (hfib x w).mpr hw
  have eq (x : X) (hx : x ∈ a.idx) :
      (∫ z in a.cut B x, density jX F x z) =
        ∑ y ∈ b.idx, ∫ z in (chartAt ℂ y) '' (b.piece y ∩ r ⁻¹' a.part B x),
          density jY G y z := by
    let H (y : Y) := patchSum jX fib A x (a.part B x) (b.piece y)
    have hpatch (y : Y) (hy : y ∈ b.idx) :=
      integrate_patch b jX jY r J fib hr hfib hjX hjY x y hy (a.part B x)
        (a.measurable_part B hx) (sdiff_subset.trans (a.piece_sub hx))
        (fun w h => hn w h.2) (hd y x) G A hG (fun w h => hG' w h.2)
    have heq : (a.cut B x).indicator (density jX F x) = fun z => ∑ y ∈ b.idx, H y z := by
      funext z
      by_cases hz : z ∈ a.cut B x
      · rw [indicator_of_mem hz]
        have hmem : (chartAt ℂ x).symm z ∈ a.part B x := by
          obtain ⟨v, hv, rfl⟩ := hz
          rwa [(chartAt ℂ x).left_inv (a.piece_sub hx hv.1)]
        change z ∈ (chartAt ℂ x) '' a.part B x at hz
        simp only [H, patchSum, ite_eq_left hz]
        rw [sum_fibre b _ (fun w => A w * ‖jX x z‖ ^ 2), ← Finset.sum_mul]
        exact congrArg (· * ‖jX x z‖ ^ 2) (he _ hmem.2)
      · rw [indicator_of_notMem hz]
        change z ∉ (chartAt ℂ x) '' a.part B x at hz
        simp [H, patchSum, hz]
    rw [← integral_indicator (a.measurable_cut B hx), heq,
      integral_finsetSum b.idx (f := H) (fun y hy => (hpatch y hy).1)]
    exact Finset.sum_congr rfl fun y hy => (hpatch y hy).2
  rw [← a.sum_cut B hF]
  rw [Finset.sum_congr rfl eq, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y hy => a.sum_source B b r hr hf hG hy

#print axioms atlasTransfer

end Paper60.OggPort.Cauchy
