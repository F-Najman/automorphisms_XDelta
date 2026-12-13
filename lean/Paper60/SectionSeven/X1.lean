import Paper60.SectionSeven.LargeLevels
import NormalizerDelta.Gamma1Count

/-! # The least-prime point-count test on the signed Γ₁ family -/

namespace Paper60.SectionSeven

/-- Failures of the estimate on X₁ at levels at least 13. -/
def x1PointCountExceptions : List ℕ :=
  [13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 30, 32, 34, 36, 42,
    48, 60]

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem x1Scan :
    ((List.range' 13 488).filter fun n =>
      decide (¬ pointCountBound n (n.totient / 2))) = x1PointCountExceptions := by
  decide +kernel

/-- This is an equivalence for the estimate, with no assertion of a gonality
upper bound on the levels in the list. -/
theorem x1PointCount_iff {n : ℕ} [NeZero n] (hn : 13 ≤ n) :
    ¬ pointCountBound n (NormalizerLean.pmOne n).index ↔ n ∈ x1PointCountExceptions := by
  have hi : 1 ≤ n.totient / 2 :=
    NormalizerLean.index_pmOne (N := n) (by omega) ▸ (NormalizerLean.pmOne n).index_pos
  rw [NormalizerLean.index_pmOne (by omega), ← x1Scan, List.mem_filter,
    List.mem_range'_1, decide_eq_true_eq]
  refine ⟨fun h => ⟨⟨hn, ?_⟩, h⟩, fun h => h.2⟩
  by_contra! hlarge
  have h1 := (largeLevelExceptions_iff (show 500 < n by omega)).mp
    (fun hb => h (pointCountBound_mono hi hb))
  have hc : largeTraceLevels.all (fun m => decide (pointCountBound m (m.totient / 2))) = true := by
    decide +kernel
  exact h (of_decide_eq_true (List.all_eq_true.mp hc n h1))

theorem x1PointCount_above_60 {n : ℕ} [NeZero n] (hn : 60 < n) :
    pointCountBound n (NormalizerLean.pmOne n).index := by
  by_contra h
  have hx := (x1PointCount_iff (show 13 ≤ n by omega)).mp h
  have hc : x1PointCountExceptions.all (fun m => decide (m ≤ 60)) = true := by decide
  exact hn.not_ge (of_decide_eq_true (List.all_eq_true.mp hc n hx))

end Paper60.SectionSeven
