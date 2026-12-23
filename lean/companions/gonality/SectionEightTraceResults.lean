import CheckTraceFamily93
import CheckTraceFamily117
import CheckTraceFamily125
import CheckTraceFamily88
import CheckTraceFamily112
import CheckTraceFamily160
import CheckTraceFamily200
import CheckTraceFamily78
import CheckTraceFamily102
import CheckTraceFamily114
import CheckTraceFamily66
import CheckTraceFamily68
import CheckTraceFamily150
import CheckTraceFamily90
import SectionEightTracePlan

/-! # The uniform Hecke certificates and the remaining list in Section 8

At these 14 levels one trace suffices for every subgroup. The resulting
reduction uses 87 individual trace inequalities, one norm difference
and the 82 separately classified inputs.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionEight
open IndependentWork.GenusEnumeration SectionSeven CharacterHeckeWork.ResidualTraceAssembly

namespace Scan

theorem family_witness {n p : ℕ} (hm : (n,p) ∈ familyPrimes) : StrictTraceDelta n p := by
  simp only [familyPrimes, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hm
  rcases hm with
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ |
    ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact Brandt.Eight93.strictTrace93
  · exact Brandt.Eight117.strictTrace117
  · exact Brandt.Eight125.strictTrace125
  · exact Brandt.Eight88.strictTrace88
  · exact Brandt.Eight112.strictTrace112
  · exact Brandt.Eight160.strictTrace160
  · exact Brandt.Eight200.strictTrace200
  · exact Brandt.Eight78.strictTrace78
  · exact Brandt.Eight102.strictTrace102
  · exact Brandt.Eight114.strictTrace114
  · exact Brandt.Eight66.strictTrace66
  · exact Brandt.Eight68.strictTrace68
  · exact Brandt.Eight150.strictTrace150
  · exact Brandt.Eight90.strictTrace90

#print axioms family_witness

/-- The good prime need only be common to the subgroups at the given level. -/
theorem full_at_family {n : ℕ} [NeZero n] (hn : n ∈ familyLevels)
    (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H) : passesFull H := by
  obtain ⟨⟨k,p⟩,hp,rfl⟩ := List.mem_map.mp hn
  exact passes_family hp (family_witness hp) H hs

theorem solved_at_requested_prime {n p m s : ℕ} [NeZero n]
    (hj : ((n,m,s),p) ∈ traceJobs) (hm : (n,p) ∈ familyPrimes)
    (hv : validB n m = true) : TraceTest hj hv :=
  family_trace_test hj (family_witness hm) hv

theorem family_modular {n : ℕ} [NeZero n] (hn : n ∈ familyLevels)
    (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H)
    (hg : 2 ≤ Analytic.genus (gammaDelta n H)) : both n H :=
  both_of_full H hs hg (full_at_family hn H hs)

theorem boosted_quota {n : ℕ} [NeZero n] (h1 : 13 ≤ n) (h2 : n ≤ 200) :
    boostedQuota n ≤ countWith fullTest n := by
  unfold boostedQuota
  split
  · next hn =>
    unfold eligibleCount
    rw [← genusTwoCount_eq_countTable h1 h2]
    exact all_le_full n (full_at_family hn)
  · exact full_quota h1 h2

theorem family_full_count : 1274 ≤ ∑ n ∈ Finset.Icc 13 200, countWith fullTest n := by
  rw [← boostedQuota_eq]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
  let : NeZero n := ⟨by omega⟩
  exact boosted_quota h1 h2

theorem family_both_count : 1274 ≤ ∑ n ∈ Finset.Icc 13 200, countWith both n := by
  refine family_full_count.trans (Finset.sum_le_sum fun n hn => ?_)
  have := (Finset.mem_Icc.mp hn).1
  let : NeZero n := ⟨by omega⟩
  exact fullTest_le_modular n

theorem family_residual_le : (∑ n ∈ Finset.Icc 13 200, countWith residual n) ≤ 170 :=
  residual_of_full family_full_count

theorem residual_pending {n : ℕ} [NeZero n] (h1 : 13 ≤ n) (h2 : n ≤ 200)
    (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H) (hg : 2 ≤ Analytic.genus (gammaDelta n H))
    (hr : residual n H) :
    ∃ m s, (n,m,s) ∈ pendingPairs ∧ ∃ hv : validB n m = true, maskSub m hv = H := by
  obtain ⟨m,s,hm,hv,h⟩ := residual_listed h1 h2 H hs hg hr
  exact ⟨m,s,List.mem_filter.mpr ⟨hm,decide_eq_true fun hf => hr.2 (full_at_family hf H hs)⟩,hv,h⟩

#print axioms solved_at_requested_prime
#print axioms full_at_family
#print axioms family_modular
#print axioms family_full_count
#print axioms family_both_count
#print axioms family_residual_le
#print axioms residual_pending
end Scan

open Scan
local notation "ℚbar" => AlgebraicClosure ℚ

def PendingExclusion (ι : ℚbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (n m s : ℕ) [NeZero n], (n,m,s) ∈ pendingPairs →
    ∀ (hv : validB n m = true) a, IsFourierModular n (maskSub m hv) ι a

theorem theorem11_iff_pending (ι : ℚbar →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ PendingExclusion ι := by
  constructor
  · intro h n m s _ hm
    exact (theorem11_iff_list ι).mp h n m s (List.mem_filter.mp hm).1
  · intro h
    apply (theorem11_iff_residual ι).mpr
    intro n _ H h1 h2 hs hg he hf
    rw [genusFF_eq_analyticGenus] at hg
    obtain ⟨m,s,hm,hv,rfl⟩ := residual_pending h1 h2 H hs hg ⟨he,hf⟩
    exact h n m s hm hv

def PendingTraces : Prop :=
  ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
    ((n,m,s),p) ∈ pendingJobs → ∀ hv : validB n m = true, TraceTest h hv

theorem theorem11_iff_other_after_families (ι : ℚbar →ₐ[ℚ] ℂ)
    (ht : PendingTraces) (hd : DifferenceInput) :
    AnalyticTheorem11 ↔ OtherExclusion ι := by
  constructor
  · intro h n m s _ hm
    exact (theorem11_iff_list ι).mp h n m s (List.mem_filter.mp hm).1
  · intro h
    apply (theorem11_iff_pending ι).mpr
    intro n m s _ hm hv
    obtain ⟨hl,hn⟩ := List.mem_filter.mp hm
    by_cases hj : (n,m,s) ∈ tracePairs
    · obtain ⟨⟨⟨a,b,c⟩,p⟩,hp,he⟩ := List.mem_map.mp hj
      change (a,b,c) = (n,m,s) at he
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact (both_of_trace_job hp hv (ht a b c p hp (List.mem_filter.mpr ⟨hp,hn⟩) hv)).2 ι
    by_cases he : (n,m,s) = differencePair
    · simp only [differencePair, Prod.mk.injEq] at he
      obtain ⟨rfl,rfl,rfl⟩ := he
      exact (both_of_difference_job hv (hd hv)).2 ι
    exact h n m s (List.mem_filter.mpr ⟨hl,decide_eq_true ⟨he,hj⟩⟩) hv

#print axioms theorem11_iff_pending
#print axioms theorem11_iff_other_after_families
end Paper60.OggPort
