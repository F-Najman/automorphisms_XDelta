import SectionEightMixed33Result
import SectionEightMixed35AResult
import SectionEightMixed35BResult
import SectionEightMixed39AResult
import SectionEightMixed39BResult
import SectionEightMixed45Result
import SectionEightMixed57AResult
import SectionEightMixed57BResult
import SectionEightEisenReduction

/-! # Prime-2 trace tests and modularity for the mixed Eisenstein families

Use monotonicity on the four included subgroups at levels 35 and 39.
Each subgroup has its own CM estimate.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Mixed
open IndependentWork.GenusEnumeration SectionSeven

namespace Level33

theorem residual : ((33,0x100800402,4),2) ∈ residualJobs := by decide +kernel

theorem job : ((33,0x100800402,4),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 33 (maskSub _ valid) :=
  modular

end Level33

namespace Level35H6

theorem valid : validB 35 0x401090802 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 35 (maskSub _ valid)) = 9 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (17 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) := by
  refine Level35B.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 35 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 35 (maskSub _ valid)) :=
  cm35 _ (neg_one_mem_maskSub valid) (by rw [genus]; decide)

theorem job : ((35,0x401090802,6),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 35 (maskSub _ valid) :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level35H6

namespace Level35A

theorem residual : ((35,0x428402142,8),2) ∈ residualJobs := by decide +kernel

theorem job : ((35,0x428402142,8),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 35 (maskSub _ valid) :=
  modular

end Level35A

namespace Level35H4

theorem valid : validB 35 0x420000042 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 35 (maskSub _ valid)) = 13 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (21 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) := by
  refine Level35A.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 35 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 35 (maskSub _ valid)) :=
  cm35 _ (neg_one_mem_maskSub valid) (by rw [genus]; decide)

theorem job : ((35,0x420000042,4),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 35 (maskSub _ valid) :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level35H4

namespace Level35B

theorem residual : ((35,0x4a5090a52,12),2) ∈ residualJobs := by decide +kernel

theorem job : ((35,0x4a5090a52,12),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 35 (maskSub _ valid) :=
  modular

end Level35B

namespace Level39H6

theorem valid : validB 39 0x4000c30002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 39 (maskSub _ valid)) = 9 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (13 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) := by
  refine Level39B.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 39 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 39 (maskSub _ valid)) :=
  cm_checked valid (by decide) (by decide) [(3, 1), (13, 1)] 6
    (by decide +kernel) (by decide +kernel)

theorem job : ((39,0x4000c30002,6),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 39 (maskSub _ valid) :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level39H6

namespace Level39H4

theorem valid : validB 39 0x4002004002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 39 (maskSub _ valid)) = 17 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (27 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) := by
  refine Level39A.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 39 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 39 (maskSub _ valid)) :=
  cm_checked valid (by decide) (by decide) [(3, 1), (13, 1)] 4
    (by decide +kernel) (by decide +kernel)

theorem job : ((39,0x4002004002,4),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 39 (maskSub _ valid) :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level39H4

namespace Level39A

theorem residual : ((39,0x4482004122,8),2) ∈ residualJobs := by decide +kernel

theorem job : ((39,0x4482004122,8),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 39 (maskSub _ valid) :=
  modular

end Level39A

namespace Level39B

theorem residual : ((39,0x4822c34412,12),2) ∈ residualJobs := by decide +kernel

theorem job : ((39,0x4822c34412,12),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 39 (maskSub _ valid) :=
  modular

end Level39B

namespace Level45

theorem residual : ((45,0x1020140a0102,8),2) ∈ residualJobs := by decide +kernel

theorem job : ((45,0x1020140a0102,8),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 45 (maskSub _ valid) :=
  modular

end Level45

namespace Level57A

theorem residual : ((57,0x106402084100982,12),2) ∈ residualJobs := by decide +kernel

theorem job : ((57,0x106402084100982,12),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 57 (maskSub _ valid) :=
  modular

end Level57A

namespace Level57B

theorem residual : ((57,0x1a60a0132014196,18),2) ∈ residualJobs := by decide +kernel

theorem job : ((57,0x1a60a0132014196,18),2) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 57 (maskSub _ valid) :=
  modular

end Level57B

end Paper60.OggPort.Scan.Mixed
