import JointFive

/-! # Residual tests after levels 36, 42, 48 and 72 at prime 5 -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five
open IndependentWork.GenusEnumeration

def provedAtFive : List Job :=
  [((36,0x800000002,2),5),
   ((42,0x20020002002,4),5),
   ((48,0x800080020002,4),5),
   ((48,0x820000000082,4),5),
   ((72,0x820082820082820082,12),5),
   ((72,0x8000a00028000a0002,8),5)]

def outstanding : List Job :=
  Three.outstanding.filter fun j => decide (j ∉ provedAtFive)

theorem partition :
    provedAtFive.Nodup ∧ (provedAtFive.all fun j => decide (j ∈ Three.outstanding)) = true ∧
    outstanding.Nodup ∧ outstanding.length = 10 ∧
    ([5,7].map fun p => (outstanding.filter fun j => j.2 == p).length) = [8,2] := by
  decide +kernel

theorem solved {n m s p : ℕ} [NeZero n] (h : ((n,m,s),p) ∈ traceJobs)
    (hj : ((n,m,s),p) ∈ provedAtFive) (hv : validB n m = true) :
    TraceTest h hv ∧ both n (maskSub _ hv) := by
  by_cases hn : n = 72
  · subst n
    exact (level72 h).choose_spec
  simp only [provedAtFive, hn, false_and, List.mem_cons, Prod.mk.injEq,
    List.not_mem_nil, or_false] at hj
  rcases hj with ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ |
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  · exact ⟨Level36.trace_test, Level36.both_modular⟩
  · exact ⟨Level42.trace_test, Level42.both_modular⟩
  · exact ⟨Level48A.trace_test, Level48A.both_modular⟩
  · exact ⟨Level48B.trace_test, Level48B.both_modular⟩

theorem reduce_residual
    (other : ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
      ((n,m,s),p) ∈ outstanding → ∀ hv : validB n m = true, TraceTest h hv) :
    ResidualTraces := by
  apply Three.reduce_residual
  intro n m s p _ h hj hv
  by_cases hm : ((n,m,s),p) ∈ provedAtFive
  · exact (solved h hm hv).1
  exact other n m s p h (List.mem_filter.mpr ⟨hj, decide_eq_true hm⟩) hv

#print axioms partition
#print axioms solved
#print axioms reduce_residual

end Paper60.OggPort.Scan.Five
