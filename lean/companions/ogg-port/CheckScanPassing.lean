import CheckScanSmall
import Paper60.SectionEight.PointCount

/-! # Point-count coverage in §8 at the levels passing the uniform CM test

The first count selects the levels in `smallLevels` from the checked
table of signed subgroups. The second count allows all sixteen eligible
subgroups at level 105, where the trace at 11 covers one further case.
The geometric application of this replacement is separate.
-/

set_option autoImplicit false

namespace Paper60.OggPort.Scan

open SectionEight

theorem mem_smallLevels_105 : 105 ∈ smallLevels := by decide +kernel

theorem signedPassingCount_105 : signedPassingCount 105 = 15 :=
  (signedPassingCount_eq_table (by decide) (by decide)).trans (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 3000000 in
/-- Exactly 672 signed subgroups pass the point-count test at the
123 levels passing the uniform CM test. -/
theorem small_point_count :
    (∑ N ∈ Finset.Icc 13 200, if N ∈ smallLevels then signedPassingCount N else 0) = 672 := by
  have hc : (∑ N ∈ Finset.Icc 13 200,
      if N ∈ smallLevels then passingTable.getD (N - 13) 0 else 0) = 672 := by
    decide +kernel
  rw [← hc]
  refine Finset.sum_congr rfl fun N hn => ?_
  rw [signedPassingCount_eq_table (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2]

theorem small_point_count_with_105 :
    (∑ N ∈ Finset.Icc 13 200,
      if N = 105 then 16 else if N ∈ smallLevels then signedPassingCount N else 0) = 673 := by
  have hc : (∑ N ∈ Finset.Icc 13 200,
      ((if N ∈ smallLevels then signedPassingCount N else 0) +
        if N = 105 then 1 else 0)) = 673 := by
    rw [Finset.sum_add_distrib, small_point_count]
    simp
  rw [← hc]
  refine Finset.sum_congr rfl fun N _ => ?_
  by_cases hn : N = 105
  · subst N
    simp [mem_smallLevels_105, signedPassingCount_105]
  · simp [hn]

theorem small_point_count_with_105_inside :
    (∑ N ∈ Finset.Icc 13 200,
      if N ∈ smallLevels then (if N = 105 then 16 else signedPassingCount N) else 0) = 673 := by
  rw [← small_point_count_with_105]
  refine Finset.sum_congr rfl fun N _ => ?_
  by_cases hn : N = 105
  · subst N
    simp [mem_smallLevels_105]
  · simp [hn]

#print axioms mem_smallLevels_105
#print axioms signedPassingCount_105
#print axioms small_point_count
#print axioms small_point_count_with_105
#print axioms small_point_count_with_105_inside

end Paper60.OggPort.Scan
