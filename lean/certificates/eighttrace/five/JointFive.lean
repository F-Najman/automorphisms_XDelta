import SectionEightFive36Result
import SectionEightFive42Result
import SectionEightFive48AResult
import SectionEightFive48BResult
import PrimeThree

/-! # Prime-5 tests at levels 36, 42 and 48 with their consequences -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five
open IndependentWork.GenusEnumeration SectionSeven FullScanWork Three

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

namespace Level36

theorem job : ((36,0x800000002,2),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 36 (maskSub _ valid) :=
  modular

end Level36

namespace Level42

theorem job : ((42,0x20020002002,4),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 42 (maskSub _ valid) :=
  modular

end Level42

namespace Level48A

theorem job : ((48,0x800080020002,4),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 48 (maskSub _ valid) :=
  modular

end Level48A

namespace Level48B

theorem job : ((48,0x820000000082,4),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 48 (maskSub _ valid) :=
  modular

end Level48B

namespace Level42H2

theorem valid : validB 42 0x20000000002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 42 (maskSub _ valid)) = 25 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (48 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  refine Level42.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 42 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 42 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 1), (3, 1), (7, 1)] 0 2
    (by decide +kernel) (by decide +kernel)

theorem job : ((42,0x20000000002,2),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 42 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level42H2

namespace Level48H2

theorem valid : validB 48 0x800000000002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 48 (maskSub _ valid)) = 37 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (84 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  refine Level48A.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 48 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 48 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 4), (3, 1)] 0 2
    (by decide +kernel) (by decide +kernel)

theorem job : ((48,0x800000000002,2),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 48 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level48H2

namespace Level84H8

theorem valid : validB 84 0x8008000800a0020002002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 84 (maskSub _ valid)) = 31 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (48 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  have hm : (List.range 84).all (fun i =>
      decide ((0x8008000800a0020002002 : ℕ).testBit i = true →
        (0x20020002002 : ℕ).testBit (i % 42) = true)) = true := by decide +kernel
  refine Level42.trace_eq.ge.trans (fullTrace_of_dvd (by decide) ?_ (by decide))
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_maskSub, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  exact of_decide_eq_true (List.all_eq_true.mp hm _ (List.mem_range.mpr (ZMod.val_lt _)))
    (mem_maskSub.mp hu)

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 84 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 84 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 2), (3, 1), (7, 1)] 0 8
    (by decide +kernel) (by decide +kernel)

theorem job : ((84,0x8008000800a0020002002,8),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 84 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level84H8

end Paper60.OggPort.Scan.Five
