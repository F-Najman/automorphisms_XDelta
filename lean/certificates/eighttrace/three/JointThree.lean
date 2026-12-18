import SectionEightThree26Result
import SectionEightThree32Result
import SectionEightThree34Result
import SectionEightThree38Result
import SectionEightThree40AResult
import SectionEightEisenReduction

/-! # Prime-3 trace tests with the two inclusions at level 34 -/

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

end Paper60.OggPort.Scan.Three
