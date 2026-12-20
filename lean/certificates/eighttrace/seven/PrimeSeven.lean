import JointSeven

/-! # All remaining independent Section 8 traces are at 5. -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Seven
open IndependentWork.GenusEnumeration

def provedAtSeven : List Job :=
  [((60,0x802802000802802,8),7), ((60,0x8020200a0080802,8),7)]

def outstanding : List Job :=
  Five.outstanding.filter fun j => decide (j ∉ provedAtSeven)

theorem partition :
    provedAtSeven.Nodup ∧ (provedAtSeven.all fun j => decide (j ∈ Five.outstanding)) = true ∧
    outstanding.Nodup ∧ outstanding.length = 8 ∧
    (outstanding.all fun j => j.2 == 5) = true ∧
    outstanding.map (fun j => j.1.1) = [84,84,84,96,96,108,108,144] := by
  decide +kernel

theorem reduce_residual
    (other : ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
      ((n,m,s),p) ∈ outstanding → ∀ hv : validB n m = true, TraceTest h hv) :
    ResidualTraces := by
  apply Five.reduce_residual
  intro n m s p _ h hj hv
  by_cases hn : n = 60
  · subst n
    exact (level60 h).choose_spec.1
  apply other n m s p h _ hv
  exact List.mem_filter.mpr ⟨hj, by simp [provedAtSeven, hn]⟩

#print axioms partition
#print axioms reduce_residual

end Paper60.OggPort.Scan.Seven
