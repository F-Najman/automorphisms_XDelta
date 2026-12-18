import JointMixed
import Joint

/-! # All residual trace tests at 2 in §8

Combine the mixed-level certificates and the four level-63 certificates.
This reduction can be applied directly to the existing ResidualTraces premise.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Mixed
open IndependentWork.GenusEnumeration

private def twoJobs : List Job :=
  [((33,0x100800402,4),2),
   ((35,0x428402142,8),2),
   ((35,0x4a5090a52,12),2),
   ((39,0x4482004122,8),2),
   ((39,0x4822c34412,12),2),
   ((45,0x1020140a0102,8),2),
   ((57,0x106402084100982,12),2),
   ((57,0x1a60a0132014196,18),2),
   ((63,0x4490014002800922,12),2),
   ((63,0x6880800180010116,12),2),
   ((63,0x40840a0420502102,12),2),
   ((63,0x40a05020040a0502,12),2)]

private theorem covers_two :
    (residualJobs.filter fun j => j.2 == 2).all (fun j => decide (j ∈ twoJobs)) = true := by
  decide +kernel

private def Checked : Job → Prop
  | ((n,m,s),p) => ∀ [NeZero n] (h : ((n,m,s),p) ∈ traceJobs) (hv : validB n m = true),
      TraceTest h hv ∧ both n (maskSub _ hv)

private theorem checked {j : Job} (hj : j ∈ twoJobs) : Checked j := by
  simp only [twoJobs, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ => ⟨Level33.trace_test, Level33.both_modular⟩
  · exact fun _ _ => ⟨Level35A.trace_test, Level35A.both_modular⟩
  · exact fun _ _ => ⟨Level35B.trace_test, Level35B.both_modular⟩
  · exact fun _ _ => ⟨Level39A.trace_test, Level39A.both_modular⟩
  · exact fun _ _ => ⟨Level39B.trace_test, Level39B.both_modular⟩
  · exact fun _ _ => ⟨Level45.trace_test, Level45.both_modular⟩
  · exact fun _ _ => ⟨Level57A.trace_test, Level57A.both_modular⟩
  · exact fun _ _ => ⟨Level57B.trace_test, Level57B.both_modular⟩
  · exact fun _ _ => ⟨Eisen.Level63A.trace_test, Eisen.Level63A.modular⟩
  · exact fun _ _ => ⟨Eisen.Level63B.trace_test, Eisen.Level63B.modular⟩
  · exact fun _ _ => ⟨Eisen.Level63C.trace_test, Eisen.Level63C.modular⟩
  · exact fun _ _ => ⟨Eisen.Level63D.trace_test, Eisen.Level63D.modular⟩

/-- Both the strict trace test and the two modularity conclusions at every residual row at 2. -/
theorem residual_two {n m s : ℕ} [NeZero n] (h : ((n,m,s),2) ∈ traceJobs)
    (hj : ((n,m,s),2) ∈ residualJobs) (hv : validB n m = true) :
    TraceTest h hv ∧ both n (maskSub _ hv) := by
  have hm : ((n,m,s),2) ∈ twoJobs := of_decide_eq_true
    (List.all_eq_true.mp covers_two _ (List.mem_filter.mpr ⟨hj, rfl⟩))
  exact checked hm h hv

/-- It now suffices to supply the tests away from 2. -/
theorem reduce_residual
    (other : ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
      ((n,m,s),p) ∈ residualJobs → p ≠ 2 → ∀ hv : validB n m = true, TraceTest h hv) :
    ResidualTraces := by
  intro n m s p _ h hj hv
  by_cases hp : p = 2
  · subst p
    exact (residual_two h hj hv).1
  exact other n m s p h hj hp hv

#print axioms reduce_residual
#print axioms residual_two

end Paper60.OggPort.Scan.Mixed
