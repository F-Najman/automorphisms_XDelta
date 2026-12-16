import SectionEightTraceResults
import SectionEightTraceDivisor

/-! # The 61 sufficient individual Hecke tests in Section 8

At a fixed level we can use the inclusion of diamond subgroups. Four
more inequalities follow by transferring oldforms between levels.
-/

set_option autoImplicit false

namespace Paper60.OggPort
open Scan

theorem pendingTraces_iff_basic : PendingTraces ↔ BasicTraces := by
  constructor
  · intro ht n m s p _ h hj
    exact ht n m s p h (List.mem_filter.mp (List.mem_filter.mp hj).1).1
  · intro ht n m s p _ h hj hv
    exact trace_of_cover (maximal_of_basic ht) h hj hv

theorem theorem11_iff_other_of_basic (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (ht : BasicTraces) (hd : DifferenceInput) :
    AnalyticTheorem11 ↔ OtherExclusion ι :=
  theorem11_iff_other_after_families ι (pendingTraces_iff_basic.mpr ht) hd

#print axioms pendingTraces_iff_basic
#print axioms theorem11_iff_other_of_basic
end Paper60.OggPort
