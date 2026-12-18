import SectionEightThree26Result
import SectionEightThree28Result
import SectionEightThree32Result
import SectionEightThree34Result
import SectionEightThree38Result
import SectionEightThree40AResult
import SectionEightThree40BResult
import SectionEightThree44Result
import SectionEightThree50Result
import SectionEightThree56AResult
import SectionEightThree56BResult
import SectionEightThree64Result
import SectionEightThree100Result
import SectionEightEisenReduction

/-! # Prime-3 trace tests and modularity, including smaller subgroups -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three
open IndependentWork.GenusEnumeration SectionSeven FullScanWork

namespace Level26

theorem residual : ((26,0x2000002,2),3) ∈ residualJobs := by decide +kernel

theorem job : ((26,0x2000002,2),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 26 (maskSub _ valid) :=
  modular

end Level26

namespace Level28

theorem residual : ((28,0x8000002,2),3) ∈ residualJobs := by decide +kernel

theorem job : ((28,0x8000002,2),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 28 (maskSub _ valid) :=
  modular

end Level28

namespace Level32

theorem residual : ((32,0x80000002,2),3) ∈ residualJobs := by decide +kernel

theorem job : ((32,0x80000002,2),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 32 (maskSub _ valid) :=
  modular

end Level32

namespace Level34H2

theorem valid : validB 34 0x200000002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 34 (maskSub _ valid)) = 21 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (20 : ℝ) ≤ fullTrace (maskSub _ valid) 3 (by decide) := by
  refine Level34.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 34 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 34 (maskSub _ valid)) :=
  uniform_cm valid (by decide) (by decide)
    (Small69.cand_small (fs := [(2, 1), (17, 1)]) (Fac69.facB_sound (by decide +kernel))
      (by decide) (by decide +kernel)) (by decide +kernel)

theorem job : ((34,0x200000002,2),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 34 (maskSub _ valid) :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level34H2

namespace Level34H4

theorem valid : validB 34 0x200202002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 34 (maskSub _ valid)) = 9 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (20 : ℝ) ≤ fullTrace (maskSub _ valid) 3 (by decide) := by
  refine Level34.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 34 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 34 (maskSub _ valid)) :=
  uniform_cm valid (by decide) (by decide)
    (Small69.cand_small (fs := [(2, 1), (17, 1)]) (Fac69.facB_sound (by decide +kernel))
      (by decide) (by decide +kernel)) (by decide +kernel)

theorem job : ((34,0x200202002,4),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 34 (maskSub _ valid) :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level34H4

namespace Level34

theorem residual : ((34,0x20228a202,8),3) ∈ residualJobs := by decide +kernel

theorem job : ((34,0x20228a202,8),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 34 (maskSub _ valid) :=
  modular

end Level34

namespace Level38

theorem residual : ((38,0x2088000882,6),3) ∈ residualJobs := by decide +kernel

theorem job : ((38,0x2088000882,6),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 38 (maskSub _ valid) :=
  modular

end Level38

namespace Level40A

theorem residual : ((40,0x8020000802,4),3) ∈ residualJobs := by decide +kernel

theorem job : ((40,0x8020000802,4),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 40 (maskSub _ valid) :=
  modular

end Level40A

namespace Level40H4

theorem valid : validB 40 0x8080000202 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 40 (maskSub _ valid)) = 13 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (24 : ℝ) ≤ fullTrace (maskSub _ valid) 3 (by decide) := by
  refine Level40B.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 40 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 40 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (5, 1)] 0 4
    (by decide +kernel) (by decide +kernel)

theorem job : ((40,0x8080000202,4),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 40 (maskSub _ valid) :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level40H4

namespace Level40B

theorem residual : ((40,0x8280820282,8),3) ∈ residualJobs := by decide +kernel

theorem job : ((40,0x8280820282,8),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 40 (maskSub _ valid) :=
  modular

end Level40B

namespace Level44

theorem residual : ((44,0x80000a00002,4),3) ∈ residualJobs := by decide +kernel

theorem job : ((44,0x80000a00002,4),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 44 (maskSub _ valid) :=
  modular

end Level44

namespace Level50

theorem residual : ((50,0x2080000000082,4),3) ∈ residualJobs := by decide +kernel

theorem job : ((50,0x2080000000082,4),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 50 (maskSub _ valid) :=
  modular

end Level50

namespace Level56A

theorem residual : ((56,0x80828282828202,12),3) ∈ residualJobs := by decide +kernel

theorem job : ((56,0x80828282828202,12),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 56 (maskSub _ valid) :=
  modular

end Level56A

namespace Level56H6

theorem valid : validB 56 0x80800082000202 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 56 (maskSub _ valid)) = 21 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (40 : ℝ) ≤ fullTrace (maskSub _ valid) 3 (by decide) := by
  refine Level56A.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 56 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 56 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (7, 1)] 0 6
    (by decide +kernel) (by decide +kernel)

theorem job : ((56,0x80800082000202,6),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 56 (maskSub _ valid) :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level56H6

namespace Level56B

theorem residual : ((56,0x800a002800a002,8),3) ∈ residualJobs := by decide +kernel

theorem job : ((56,0x800a002800a002,8),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 56 (maskSub _ valid) :=
  modular

end Level56B

namespace Level64

theorem residual : ((64,0x8002800280028002,8),3) ∈ residualJobs := by decide +kernel

theorem job : ((64,0x8002800280028002,8),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 64 (maskSub _ valid) :=
  modular

end Level64

namespace Level100

theorem residual : ((100,0x80a0280a0280a0280a0280a02,20),3) ∈ residualJobs := by decide +kernel

theorem job : ((100,0x80a0280a0280a0280a0280a02,20),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 100 (maskSub _ valid) :=
  modular

end Level100

end Paper60.OggPort.Scan.Three
