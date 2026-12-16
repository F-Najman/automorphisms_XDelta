import SectionEightEta45
import SectionEightEta56
import SectionEightEta80A
import SectionEightEta80B

/-! # Four individual trace tests in Section 8

Remove the four certified rows both from the independent jobs and from
the finite list of possible counterexamples. No assertion that a whole
level passes the uniform test is needed.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open SectionEight IndependentWork.GenusEnumeration

namespace Scan

def etaJobs : List Job :=
  [((45,17594870480898,6),2), ((56,38465316967164450,12),3),
   ((80,607417273980370865883650,16),3), ((80,758087404035001534128650,16),3)]

def openJobs := basicJobs.filter fun j => decide (j ∉ etaJobs)

def openPairs := pendingPairs.filter fun x => decide (x ∉ etaJobs.map Prod.fst)

theorem eta_partition :
    etaJobs.Nodup ∧ (etaJobs.all fun j => decide (j ∈ basicJobs)) = true ∧
    openJobs.Nodup ∧ openJobs.length = 57 ∧
    ([2,3,5,7].map fun q => (openJobs.filter fun x => x.2 == q).length) = [28,13,14,2] ∧
    openPairs.Nodup ∧ openPairs.length = 166 ∧
    (openPairs.map Prod.fst).eraseDups.length = 54 ∧
    (pendingJobs.filter fun j => decide (j ∉ etaJobs)).length = 83 := by
  decide +kernel

theorem eta_trace {n m s p : ℕ} [NeZero n] (h : ((n,m,s),p) ∈ traceJobs)
    (he : ((n,m,s),p) ∈ etaJobs) (hv : validB n m = true) : TraceTest h hv := by
  simp only [etaJobs, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩ |
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩ | ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  · exact lt_of_lt_of_le (by norm_num) (Eta.Level45.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eta.Level56.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eta.Level80A.lower hv)
  · exact lt_of_lt_of_le (by norm_num) (Eta.Level80B.lower hv)

theorem eta_both {n m s : ℕ} [NeZero n] (h : (n,m,s) ∈ etaJobs.map Prod.fst)
    (hv : validB n m = true) : both n (maskSub m hv) := by
  obtain ⟨⟨x,p⟩,he,hx⟩ := List.mem_map.mp h
  change x = _ at hx
  subst x
  have hb : ((n,m,s),p) ∈ basicJobs :=
    of_decide_eq_true (List.all_eq_true.mp eta_partition.2.1 _ he)
  have ht := (List.mem_filter.mp (List.mem_filter.mp (List.mem_filter.mp hb).1).1).1
  exact both_of_trace_job ht hv (eta_trace ht he hv)

def OpenTraces : Prop :=
  ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
    ((n,m,s),p) ∈ openJobs → ∀ hv : validB n m = true, TraceTest h hv

theorem basic_iff_open : BasicTraces ↔ OpenTraces := by
  constructor
  · intro ht n m s p _ h hj
    exact ht n m s p h (List.mem_filter.mp hj).1
  · intro ht n m s p _ h hj
    by_cases he : ((n,m,s),p) ∈ etaJobs
    · exact eta_trace h he
    · exact ht n m s p h (List.mem_filter.mpr ⟨hj,decide_eq_true he⟩)

/-- Failing modularity outside the five exceptional cases forces membership
in the shorter list, even if the group fails the original uniform test. -/
theorem listed_of_not_both {n : ℕ} [NeZero n] (h1 : 13 ≤ n) (h2 : n ≤ 200)
    (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H) (hg : 2 ≤ Analytic.genus (gammaDelta n H))
    (hne : ¬ positive n H) (hb : ¬ both n H) :
    ∃ m s, (n,m,s) ∈ openPairs ∧ ∃ hv : validB n m = true, maskSub m hv = H := by
  have hr : residual n H := ⟨hne, fun h => hb (both_of_full H hs hg h)⟩
  obtain ⟨m,s,hm,hv,rfl⟩ := residual_pending h1 h2 H hs hg hr
  exact ⟨m,s,List.mem_filter.mpr ⟨hm,decide_eq_true fun he => hb (eta_both he hv)⟩,hv,rfl⟩

def openAt (n : ℕ) := (openPairs.filter fun x => x.1 == n).toFinset

/-- Count actual groups by injecting each missing case into the remaining
codes. This avoids assuming that an individual success adds to the lower
bound from the uniform test. -/
theorem count_of_list {n : ℕ} [NeZero n] (h1 : 13 ≤ n) (h2 : n ≤ 200)
    (hne : ∀ i, ¬ exceptionalIndex n i) :
    eligibleCount n ≤ countWith both n + (openAt n).card := by
  classical
  let G := Subgroup (ZMod n)ˣ
  let E := {H : G // (-1 : (ZMod n)ˣ) ∈ H ∧
    ∃ _ : (gammaDelta n H).FiniteIndex, 2 ≤ Analytic.genus (gammaDelta n H)}
  let A := {x : E // both n x.val}
  let B := {x : E // ¬ both n x.val}
  have code (x : B) : ∃ t : ↥(openAt n), ∃ hv : validB n t.val.2.1 = true,
      maskSub t.val.2.1 hv = x.val.val := by
    have hs := x.val.2.1
    have hne' : ¬ positive n x.val.val :=
      fun h => hne _ ((exceptionalIndex_iff _ hs).mpr h)
    obtain ⟨m,s,hm,hv,hx⟩ := listed_of_not_both h1 h2 _ hs x.val.2.2.choose_spec hne' x.2
    exact ⟨⟨(n,m,s),List.mem_toFinset.mpr (List.mem_filter.mpr ⟨hm, beq_self_eq_true _⟩)⟩,hv,hx⟩
  choose f hf using code
  have hi : Function.Injective f := by
    intro x y he
    obtain ⟨hx,hx'⟩ := hf x
    obtain ⟨hy,hy'⟩ := hf y
    apply Subtype.ext
    apply Subtype.ext
    rw [← hx', ← hy']
    congr 1
    exact congrArg (fun t : ↥(openAt n) => t.val.2.1) he
  have hb : Nat.card B ≤ (openAt n).card := by
    refine (Nat.card_le_card_of_injective f hi).trans ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have ha : Nat.card A ≤ countWith both n := by
    unfold countWith
    refine Nat.card_le_card_of_injective (fun x : A =>
      ⟨x.val.val,x.val.2.1,x.val.2.2,inferInstance,x.2⟩) ?_
    intro x y h
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')
  unfold eligibleCount
  rw [← genusTwoCount_eq_countTable h1 h2]
  change Nat.card E ≤ _
  rw [Nat.card_congr (Equiv.sumCompl (fun x : E => both n x.val)).symm, Nat.card_sum]
  exact Nat.add_le_add ha hb

def etaQuota (n : ℕ) :=
  if n ∈ [45,56,80] then eligibleCount n - (openAt n).card else boostedQuota n

theorem etaQuota_eq : (∑ n ∈ Finset.Icc 13 200, etaQuota n) = 1278 := by decide +kernel

theorem eta_both_count : 1278 ≤ ∑ n ∈ Finset.Icc 13 200, countWith both n := by
  rw [← etaQuota_eq]
  refine Finset.sum_le_sum fun n hn => ?_
  obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp hn
  let : NeZero n := ⟨by omega⟩
  unfold etaQuota
  split
  · next h =>
    apply Nat.sub_le_iff_le_add.mpr
    apply count_of_list h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at h
    intro i
    unfold exceptionalIndex
    omega
  · exact (boosted_quota h1 h2).trans (fullTest_le_modular n)

#print axioms listed_of_not_both
#print axioms eta_both_count
end Scan
open Scan AlgebraicCurve ModularCurve Paper60.Specialization

def OpenExclusion (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) : Prop :=
  ∀ (n m s : ℕ) [NeZero n], (n,m,s) ∈ openPairs →
    ∀ (hv : validB n m = true) a, IsFourierModular n (maskSub m hv) ι a

theorem theorem11_iff_open (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ OpenExclusion ι := by
  rw [theorem11_iff_pending ι]
  constructor
  · intro h n m s _ hm
    exact h n m s (List.mem_filter.mp hm).1
  · intro h n m s _ hm hv
    by_cases he : (n,m,s) ∈ etaJobs.map Prod.fst
    · exact (eta_both he hv).2 ι
    · exact h n m s (List.mem_filter.mpr ⟨hm,decide_eq_true he⟩) hv

theorem theorem11_iff_other_after_eta (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (ht : OpenTraces) (hd : DifferenceInput) :
    AnalyticTheorem11 ↔ OtherExclusion ι :=
  theorem11_iff_other_of_basic ι (basic_iff_open.mpr ht) hd

#print axioms theorem11_iff_open
#print axioms Scan.eta_partition
#print axioms Scan.eta_both
#print axioms Scan.basic_iff_open
#print axioms theorem11_iff_other_after_eta

end Paper60.OggPort
