import ThreeTransfer
import PrimeTwo

/-! # Section 8 residual trace tests after the tests at 2 and 3 -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three
open IndependentWork.GenusEnumeration

def provedAtThree : List Job :=
  [((26,0x2000002,2),3),
   ((28,0x8000002,2),3),
   ((32,0x80000002,2),3),
   ((34,0x20228a202,8),3),
   ((38,0x2088000882,6),3),
   ((40,0x8020000802,4),3),
   ((40,0x8280820282,8),3),
   ((44,0x80000a00002,4),3),
   ((50,0x2080000000082,4),3),
   ((56,0x80828282828202,12),3),
   ((56,0x800a002800a002,8),3),
   ((64,0x8002800280028002,8),3),
   ((100,0x80a0280a0280a0280a0280a02,20),3)]

def outstanding : List Job :=
  residualJobs.filter fun j => decide (j.2 ≠ 2 ∧ j ∉ provedAtThree)

theorem partition :
    provedAtThree.Nodup ∧ (provedAtThree.all fun j => decide (j ∈ residualJobs)) = true ∧
    outstanding.Nodup ∧ outstanding.length = 16 ∧
    ([3,5,7].map fun p => (outstanding.filter fun j => j.2 == p).length) = [0,14,2] := by
  decide +kernel

private def Checked : Job → Prop
  | ((n,m,s),p) => ∀ [NeZero n] (h : ((n,m,s),p) ∈ traceJobs) (hv : validB n m = true),
      TraceTest h hv ∧ both n (maskSub _ hv)

private theorem checked {j : Job} (hj : j ∈ provedAtThree) : Checked j := by
  simp only [provedAtThree, List.mem_cons, List.not_mem_nil, or_false] at hj
  rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact fun _ _ => ⟨Level26.trace_test, Level26.both_modular⟩
  · exact fun _ _ => ⟨Level28.trace_test, Level28.both_modular⟩
  · exact fun _ _ => ⟨Level32.trace_test, Level32.both_modular⟩
  · exact fun _ _ => ⟨Level34.trace_test, Level34.both_modular⟩
  · exact fun _ _ => ⟨Level38.trace_test, Level38.both_modular⟩
  · exact fun _ _ => ⟨Level40A.trace_test, Level40A.both_modular⟩
  · exact fun _ _ => ⟨Level40B.trace_test, Level40B.both_modular⟩
  · exact fun _ _ => ⟨Level44.trace_test, Level44.both_modular⟩
  · exact fun _ _ => ⟨Level50.trace_test, Level50.both_modular⟩
  · exact fun _ _ => ⟨Level56A.trace_test, Level56A.both_modular⟩
  · exact fun _ _ => ⟨Level56B.trace_test, Level56B.both_modular⟩
  · exact fun _ _ => ⟨Level64.trace_test, Level64.both_modular⟩
  · exact fun _ _ => ⟨Level100.trace_test, Level100.both_modular⟩

theorem solved {n m s : ℕ} [NeZero n] (h : ((n,m,s),3) ∈ traceJobs)
    (hj : ((n,m,s),3) ∈ provedAtThree) (hv : validB n m = true) :
    TraceTest h hv ∧ both n (maskSub _ hv) :=
  checked hj h hv

/-- All independent prime-3 tests in this reduction give both modularity conclusions. -/
theorem prime_three {n m s : ℕ} [NeZero n] (h : ((n,m,s),3) ∈ traceJobs)
    (hj : ((n,m,s),3) ∈ residualJobs) (hv : validB n m = true) :
    TraceTest h hv ∧ both n (maskSub _ hv) := by
  have hall : ((residualJobs.filter fun j => j.2 == 3).all
      fun j => decide (j ∈ provedAtThree)) = true := by decide +kernel
  refine solved h ?_ hv
  exact of_decide_eq_true (List.all_eq_true.mp hall _ (List.mem_filter.mpr ⟨hj, rfl⟩))

theorem remaining_primes {j : Job} (hj : j ∈ outstanding) : j.2 = 5 ∨ j.2 = 7 := by
  have hall : (outstanding.all fun x => decide (x.2 = 5 ∨ x.2 = 7)) = true := by decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp hall _ hj)

/-- Apply directly to the residual trace premise of the Section 8 reduction. -/
theorem reduce_residual
    (other : ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
      ((n,m,s),p) ∈ outstanding → ∀ hv : validB n m = true, TraceTest h hv) :
    ResidualTraces := by
  apply Mixed.reduce_residual
  intro n m s p _ h hj hp hv
  by_cases hm : ((n,m,s),p) ∈ provedAtThree
  · exact (checked hm h hv).1
  exact other n m s p h (List.mem_filter.mpr ⟨hj, decide_eq_true ⟨hp, hm⟩⟩) hv

#print axioms partition
#print axioms solved
#print axioms prime_three
#print axioms remaining_primes
#print axioms reduce_residual

end Paper60.OggPort.Scan.Three
