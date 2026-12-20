import SectionEightOrders

/-! # Accounting for the individual trace proofs at odd prime-power levels -/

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

/-- Includes the subgroup of order six at 37, by inclusion. -/
def eisenJobs : List Job :=
  [((17,65538,2),2),
   ((19,262146,2),2),
   ((23,4194306,2),2),
   ((25,16777218,2),2),
   ((27,67108866,2),2),
   ((29,268570626,4),2),
   ((29,332473074,14),2),
   ((31,1753317654,10),2),
   ((37,70866960450,4),2),
   ((37,96068509338,18),2),
   ((37,68920806402,6),2),
   ((43,4604204941506,6),2),
   ((43,7185620863254,14),2),
   ((61,1154470721324345346,12),2),
   ((61,1455791217086302986,20),2),
   ((61,1662926210933060154,30),2),
   ((81,1220754839376024763499778,18),2)]

def residualJobs := openJobs.filter fun j => decide (j ∉ eisenJobs)
def afterEisenTraces := openPairs.filter fun x => decide (x ∉ eisenJobs.map Prod.fst)
def afterEisen := afterOrders.filter fun x => decide (x ∉ eisenJobs.map Prod.fst)

/-- Verify both the direct subgroups and the dependent row. -/
theorem eisen_partition :
    eisenJobs.Nodup ∧ (eisenJobs.all fun j => decide (j ∈ traceJobs ∧ j.1 ∈ afterOrders)) = true ∧
    residualJobs.Nodup ∧ residualJobs.length = 41 ∧
    ([2,3,5,7].map fun q => (residualJobs.filter fun x => x.2 == q).length) = [12,13,14,2] ∧
    (residualJobs.all fun j => decide (j.2 ≠ 2 ∨ ¬ j.1.1.Prime)) = true ∧
    afterEisen.Nodup ∧ afterEisen.length = 67 ∧
    (afterEisen.map Prod.fst).eraseDups.length = 27 := by
  decide +kernel

theorem eisen_job {j : Job} (hj : j ∈ eisenJobs) : j ∈ traceJobs :=
  (of_decide_eq_true (List.all_eq_true.mp eisen_partition.2.1 _ hj)).1

def ResidualTraces : Prop :=
  ∀ (n m s p : ℕ) [NeZero n] (h : ((n,m,s),p) ∈ traceJobs),
    ((n,m,s),p) ∈ residualJobs → ∀ hv : validB n m = true, TraceTest h hv

theorem exceptional_and_trace_count :
    (∑ n ∈ Finset.Icc 13 200, (positiveCap n + (atLevel afterEisenTraces n).card)) = 154 := by
  decide +kernel

theorem exceptional_and_eisen_count :
    (∑ n ∈ Finset.Icc 13 200, (positiveCap n + (atLevel afterEisen n).card)) = 72 := by
  decide +kernel

#print axioms eisen_partition
#print axioms exceptional_and_trace_count
#print axioms exceptional_and_eisen_count
end Scan
end Paper60.OggPort
