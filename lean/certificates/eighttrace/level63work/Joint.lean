import SectionEightEisen63Norm
import SectionEightEisenReduction

/-! # Joint replay of the two level-63 Hecke tests at 2

Run in the FLT and Tau Ceti companion environment before changing the scan.
The twelve forms give a lower bound since the ambient genus is seventeen.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Eisen
open IndependentWork.GenusEnumeration

namespace Level63A

theorem residual : ((63,0x4490014002800922,12),2) ∈ residualJobs := by decide +kernel

theorem job : ((63,0x4490014002800922,12),2) ∈ traceJobs := by decide +kernel

theorem lower (hv : validB 63 0x4490014002800922 = true) :
    (30 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  rw [trace_comparison]
  exact norm_trace

theorem trace_bound : (30 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) :=
  lower valid

theorem trace_test : TraceTest job valid := by
  exact lt_of_lt_of_le (by norm_num) trace_bound

theorem modular : both 63 (maskSub _ valid) :=
  both_of_trace_job job valid trace_test

#print axioms residual
#print axioms job
#print axioms lower
#print axioms trace_bound
#print axioms trace_test
#print axioms modular
end Level63A

namespace Level63B

theorem residual : ((63,0x6880800180010116,12),2) ∈ residualJobs := by decide +kernel

theorem job : ((63,0x6880800180010116,12),2) ∈ traceJobs := by decide +kernel

theorem lower (hv : validB 63 0x6880800180010116 = true) :
    (30 : ℝ) ≤ fullTrace (maskSub _ hv) 2 (by decide) := by
  rw [trace_comparison]
  exact norm_trace

theorem trace_bound : (30 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) :=
  lower valid

theorem trace_test : TraceTest job valid := by
  exact lt_of_lt_of_le (by norm_num) trace_bound

theorem modular : both 63 (maskSub _ valid) :=
  both_of_trace_job job valid trace_test

#print axioms residual
#print axioms job
#print axioms lower
#print axioms trace_bound
#print axioms trace_test
#print axioms modular
end Level63B

end Paper60.OggPort.Scan.Eisen
