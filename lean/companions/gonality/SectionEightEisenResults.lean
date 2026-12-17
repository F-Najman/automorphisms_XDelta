import SectionEightEisenReduction
import SectionEightEisenSmall
import SectionEightEisenTheta37
import SectionEightEisenLarge
import SectionEightEisenPowers
import SectionEightEisen81

/-! # Prime-power levels of the individual Section 8 tests at 2 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open SectionEight IndependentWork.GenusEnumeration
open AlgebraicCurve ModularCurve Paper60.Specialization
local notation "Qb" => AlgebraicClosure ℚ

namespace Scan

private theorem order_six (hv : validB 37 68920806402 = true) :
    (12 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  have h : validB 37 96068509338 = true := by decide +kernel
  refine le_trans (Eisen.Level37H18.combined h) (fullTrace_antitone _ ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem eisen_trace {n m s p : ℕ} [NeZero n] (h : ((n,m,s),p) ∈ traceJobs)
    (he : ((n,m,s),p) ∈ eisenJobs) (hv : validB n m = true) : TraceTest h hv := by
  simp only [eisenJobs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ |
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ |
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ |
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ |
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ |
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level17.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level19.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level23.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level25.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level27.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level29H4.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level29H14.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level31H10.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level37H4.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level37H18.combined hv)
  · exact lt_of_lt_of_le (by norm_num) (order_six hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level43H6.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level43H14.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level61H12.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level61H20.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level61H30.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eisen.Level81H18.trace81 hv).symm.le

theorem eisen_both {n m s : ℕ} [NeZero n] (h : (n,m,s) ∈ eisenJobs.map Prod.fst)
    (hv : validB n m = true) : both n (maskSub m hv) := by
  obtain ⟨⟨x,p⟩,he,hx⟩ := List.mem_map.mp h
  change x = _ at hx
  subst x
  exact both_of_trace_job (eisen_job he) hv (eisen_trace _ he hv)

theorem open_iff_residual : OpenTraces ↔ ResidualTraces := by
  constructor
  · intro ht n m s p _ h hj
    exact ht n m s p h (List.mem_filter.mp hj).1
  · intro ht n m s p _ h hj
    by_cases he : ((n,m,s),p) ∈ eisenJobs
    · exact eisen_trace h he
    · exact ht n m s p h (List.mem_filter.mpr ⟨hj,decide_eq_true he⟩)

/-- The scan alone, without the 59 separate order arguments. -/
theorem both_count_after_traces :
    1295 ≤ ∑ n ∈ Finset.Icc 13 200, countWith both n := by
  refine count_of_cover afterEisenTraces 154 ?_ exceptional_and_trace_count
  intro n m s _ hm hv hn
  exact List.mem_filter.mpr ⟨hm, decide_eq_true (fun hj => hn (eisen_both hj hv))⟩

/-- At least 1,354 of the 1,449 eligible pairs have all automorphisms
modular in both realizations. -/
theorem both_count_after_eisen :
    1354 ≤ ∑ n ∈ Finset.Icc 13 200, countWith both n := by
  refine count_of_cover afterEisen 95 ?_ exceptional_and_eisen_count
  intro n m s _ hm hv hn
  exact List.mem_filter.mpr ⟨keep_after_orders hm hv hn,
    decide_eq_true (fun hj => hn (eisen_both hj hv))⟩

end Scan

open Scan

/-- The outstanding part of the analytic theorem is exactly the exclusion on 90 pairs. -/
theorem theorem11_iff_after_eisen (ι : Qb →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ ExclusionOn afterEisen ι := by
  rw [theorem11_iff_after_orders ι]
  constructor
  · intro h n m s _ hm
    exact h n m s (List.mem_filter.mp hm).1
  · intro h n m s _ hm hv
    by_cases hj : (n,m,s) ∈ eisenJobs.map Prod.fst
    · exact (eisen_both hj hv).2 ι
    · exact h n m s (List.mem_filter.mpr ⟨hm, by simp [hj]⟩) hv

theorem theorem11_iff_residual_orders (ι : Qb →ₐ[ℚ] ℂ)
    (ht : ResidualTraces) (hd : DifferenceInput) :
    AnalyticTheorem11 ↔ ExclusionOn remainingOrders ι :=
  theorem11_iff_remaining_orders ι (open_iff_residual.mpr ht) hd

#print axioms Scan.eisen_trace
#print axioms Scan.eisen_both
#print axioms Scan.open_iff_residual
#print axioms Scan.both_count_after_traces
#print axioms Scan.both_count_after_eisen
#print axioms theorem11_iff_after_eisen
#print axioms theorem11_iff_residual_orders
end Paper60.OggPort
