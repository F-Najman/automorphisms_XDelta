import SectionEightTraceJobs

/-! # The 14 remaining levels where one ordinary trace suffices

The same good prime works for every subgroup at a given level.
At 66, 68 and 90 this changes the proposed prime on some of the rows.
The lists below preserve the original jobs to make that change explicit.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 6200000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open Paper60.SectionEight SectionSeven IndependentWork.GenusEnumeration
open CharacterHeckeWork.ResidualTraceAssembly

def familyPrimes : List (ℕ × ℕ) :=
  [(93,2),(117,2),(125,2),(88,3),(112,3),(160,3),(200,3),
   (78,5),(102,5),(114,5),(66,7),(68,7),(150,7),(90,11)]

def familyLevels := familyPrimes.map Prod.fst

def completedJobs := traceJobs.filter fun j => decide (j.1.1 ∈ familyLevels)
def pendingJobs := traceJobs.filter fun j => decide (j.1.1 ∉ familyLevels)
def pendingPairs := remainingPairs.filter fun x => decide (x.1 ∉ familyLevels)

theorem family_spec :
    familyLevels.Nodup ∧ familyLevels.length = 14 ∧
    (familyPrimes.all fun x => decide (x.2.Prime ∧ ¬ x.2 ∣ x.1 ∧
      (x.1 ∈ smallLevels ∨ x.1 ∈ eightUniform))) = true := by decide +kernel

theorem jobs_spec :
    completedJobs.length = 40 ∧
    (completedJobs.filter fun j => j.2 == 2).length = 6 ∧
    (completedJobs.filter fun j => decide ((j.1.1,j.2) ∈ familyPrimes)).length = 32 ∧
    pendingJobs.length = 87 ∧
    ([2,3,5,7,11].map fun p => (pendingJobs.filter fun j => j.2 == p).length) =
      [34,21,26,6,0] := by decide +kernel

theorem pending_spec :
    pendingPairs.Nodup ∧ pendingPairs.length = 170 ∧
    (pendingPairs.map Prod.fst).eraseDups.length = 54 ∧
    ((pendingJobs.map Prod.fst) ++ [differencePair] ++ otherPairs).toFinset =
      pendingPairs.toFinset := by decide +kernel

def boostedQuota (n : ℕ) :=
  if n ∈ familyLevels then eligibleCount n else fullQuota n

theorem boostedQuota_eq : (∑ n ∈ Finset.Icc 13 200, boostedQuota n) = 1274 := by
  decide +kernel

variable {n p m s : ℕ} [NeZero n]

theorem family_trace_test (h : ((n,m,s),p) ∈ traceJobs)
    (ht : StrictTraceDelta n p) (hv : validB n m = true) : TraceTest h hv := by
  obtain ⟨_,hp,hg⟩ := trace_input h
  let : Fact p.Prime := ⟨hp⟩
  change ((p : ℝ) + 1)^2 < fullTrace (maskSub m hv) p hg
  rw [trace_comparison]
  exact (ht (hp.coprime_iff_not_dvd.mpr hg) (maskSub m hv)).1

theorem passes_family (h : (n,p) ∈ familyPrimes)
    (ht : StrictTraceDelta n p) (H : Subgroup (ZMod n)ˣ) (hs : -1 ∈ H) : passesFull H := by
  obtain ⟨hp,hg,hm⟩ := of_decide_eq_true (List.all_eq_true.mp family_spec.2.2 (n,p) h)
  refine ⟨p,hp,hg,Or.inl ⟨?_,Or.inr ht⟩⟩
  rcases hm with hm | hm
  · exact cm_small n hm _ hs
  · exact cm_eightUniform _ hs hm

#print axioms family_spec
#print axioms jobs_spec
#print axioms pending_spec
#print axioms boostedQuota_eq
#print axioms family_trace_test
#print axioms passes_family
end Paper60.OggPort.Scan
