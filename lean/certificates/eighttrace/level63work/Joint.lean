import SectionEightEisen63Modular
import SectionEightEisen63CResult
import SectionEightEisenReduction

/-! # Joint replay of three level-63 Hecke tests at 2

Run in the FLT and Tau Ceti companion environment before changing the scan.
Families A and B give lower bounds. The basis in C gives an exact trace.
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

theorem trace_test : TraceTest job valid := by
  exact lt_of_lt_of_le (by norm_num) trace_bound

theorem modular : both 63 (maskSub _ valid) :=
  ⟨modular_analytic, modular_fourier⟩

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

theorem trace_test : TraceTest job valid := by
  exact lt_of_lt_of_le (by norm_num) trace_bound

theorem modular : both 63 (maskSub _ valid) :=
  ⟨modular_analytic, modular_fourier⟩

#print axioms residual
#print axioms job
#print axioms lower
#print axioms trace_bound
#print axioms trace_test
#print axioms modular
end Level63B

namespace Level63C

theorem residual : ((63,0x40840a0420502102,12),2) ∈ residualJobs := by decide +kernel

theorem job : ((63,0x40840a0420502102,12),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid := by
  exact lt_of_lt_of_le (by norm_num) trace_bound

theorem modular : both 63 (maskSub _ valid) :=
  ⟨modular_analytic, modular_fourier⟩

#print axioms residual
#print axioms job
#print axioms trace_eq
#print axioms trace_bound
#print axioms trace_test
#print axioms modular
end Level63C

end Paper60.OggPort.Scan.Eisen
