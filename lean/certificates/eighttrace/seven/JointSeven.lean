import SectionEightSeven60AResult
import SectionEightSeven60BResult
import PrimeFive

/-! # The six trace jobs at level 60

For four subgroups restriction to one of the two order-eight groups
gives the strict inequality. Check the entire list of level-60 jobs.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Seven
open IndependentWork.GenusEnumeration SectionSeven Three

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

namespace Level60A

theorem job : ((60,0x802802000802802,8),7) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

end Level60A

namespace Level60B

theorem job : ((60,0x8020200a0080802,8),7) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

end Level60B

private theorem from_supergroup {m s k t : ℕ}
    (h : ((60,m,s),7) ∈ traceJobs) (hv : validB 60 m = true)
    (hk : ((60,k,t),7) ∈ traceJobs) (vw : validB 60 k = true) (ht : TraceTest hk vw)
    (hle : maskSub _ hv ≤ maskSub _ vw)
    (hg : 2 ≤ Analytic.genus (gammaDelta 60 (maskSub _ hv)))
    (hc : 2 * Module.finrank ℂ (cmSubspaceDelta 60 (maskSub _ hv)) + 1 <
      Analytic.genus (gammaDelta 60 (maskSub _ hv))) :
    ∃ v : validB 60 m = true, TraceTest h v ∧ both 60 (maskSub _ v) := by
  have hm : TraceTest h hv := lt_of_lt_of_le ht (fullTrace_antitone (by decide) hle)
  exact ⟨hv, hm, modular_at_prime (p := 7) hv (by decide) hg hc hm⟩

theorem level60 {m s p : ℕ} (h : ((60,m,s),p) ∈ traceJobs) :
    ∃ hv : validB 60 m = true, TraceTest h hv ∧ both 60 (maskSub _ hv) := by
  have cases60 : (traceJobs.filter fun j => j.1.1 == 60) =
      [((60,0x800000000000002,2),7), ((60,0x8000000a0000002,4),7),
       ((60,0x800020000080002,4),7), ((60,0x802802000802802,8),7),
       ((60,0x802000000000802,4),7), ((60,0x8020200a0080802,8),7)] := by decide +kernel
  have hj : ((60,m,s),p) ∈ traceJobs.filter (fun j => j.1.1 == 60) :=
    List.mem_filter.mpr ⟨h, rfl⟩
  rw [cases60] at hj
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
  rcases hj with ⟨⟨_,rfl,rfl⟩,rfl⟩ | ⟨⟨_,rfl,rfl⟩,rfl⟩ | ⟨⟨_,rfl,rfl⟩,rfl⟩ |
    ⟨⟨_,rfl,rfl⟩,rfl⟩ | ⟨⟨_,rfl,rfl⟩,rfl⟩ | ⟨⟨_,rfl,rfl⟩,rfl⟩
  case inr.inr.inr.inl => exact ⟨Level60A.valid, Level60A.trace_test, Level60A.modular⟩
  case inr.inr.inr.inr.inr => exact ⟨Level60B.valid, Level60B.trace_test, Level60B.modular⟩
  all_goals
    first
    | refine from_supergroup h (by decide +kernel) Level60A.job Level60A.valid Level60A.trace_test
        (by rw [Kernel.le_mask_iff]; decide +kernel) ?_ ?_
    | refine from_supergroup h (by decide +kernel) Level60B.job Level60B.valid Level60B.trace_test
        (by rw [Kernel.le_mask_iff]; decide +kernel) ?_ ?_
  all_goals
    first
    | rw [← Kernel.genusB_eq]; decide +kernel
    | exact individual_cm _ (by decide) (by decide) [(2,2),(3,1),(5,1)] 0 4
        (by decide +kernel) (by decide +kernel)
    | exact individual_cm _ (by decide) (by decide) [(2,2),(3,1),(5,1)] 0 2
        (by decide +kernel) (by decide +kernel)

#print axioms Level60A.trace_test
#print axioms Level60B.trace_test
#print axioms level60

end Paper60.OggPort.Scan.Seven
