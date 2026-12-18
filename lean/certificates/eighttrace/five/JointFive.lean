import SectionEightFive36Result
import SectionEightFive42Result
import SectionEightFive48AResult
import SectionEightFive48BResult
import SectionEightFive72AResult
import SectionEightFive72BResult
import PrimeThree

/-! # Prime-5 tests at levels 36, 42, 48 and 72 with their consequences -/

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

namespace Level72A

theorem job : ((72,0x820082820082820082,12),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 72 (maskSub _ valid) :=
  modular

end Level72A

namespace Level72B

theorem job : ((72,0x8000a00028000a0002,8),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_eq.ge

theorem both_modular : both 72 (maskSub _ valid) :=
  modular

end Level72B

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

namespace Level72H4A

theorem valid : validB 72 0x800000002800000002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 72 (maskSub _ valid)) = 41 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (84 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  refine Level72B.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 72 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 72 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (3, 2)] 2 4
    (by decide +kernel) (by decide +kernel)

theorem job : ((72,0x800000002800000002,4),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 72 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level72H4A

namespace Level72H4B

theorem valid : validB 72 0x800020000000080002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 72 (maskSub _ valid)) = 49 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (84 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  refine Level72B.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 72 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 72 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (3, 2)] 2 4
    (by decide +kernel) (by decide +kernel)

theorem job : ((72,0x800020000000080002,4),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 72 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level72H4B

namespace Level72H4C

theorem valid : validB 72 0x800080000000020002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 72 (maskSub _ valid)) = 49 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (52 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  refine Level72A.trace_eq.ge.trans (fullTrace_antitone (by decide) ?_)
  rw [Kernel.le_mask_iff]
  decide +kernel

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 72 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 72 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (3, 2)] 2 4
    (by decide +kernel) (by decide +kernel)

theorem job : ((72,0x800080000000020002,4),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 72 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level72H4C

namespace Level144H16

theorem valid : validB 144 0x8000a00028000a00028000a00028000a0002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 144 (maskSub _ valid)) = 49 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (84 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  have hm : (List.range 144).all (fun i =>
      decide ((0x8000a00028000a00028000a00028000a0002 : ℕ).testBit i = true →
        (0x8000a00028000a0002 : ℕ).testBit (i % 72) = true)) = true := by decide +kernel
  refine Level72B.trace_eq.ge.trans (fullTrace_of_dvd (by decide) ?_ (by decide))
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_maskSub, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  exact of_decide_eq_true (List.all_eq_true.mp hm _ (List.mem_range.mpr (ZMod.val_lt _)))
    (mem_maskSub.mp hu)

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 144 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 144 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 4), (3, 2)] 4 16
    (by decide +kernel) (by decide +kernel)

theorem job : ((144,0x8000a00028000a00028000a00028000a0002,16),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 144 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level144H16

namespace Level144H24

theorem valid : validB 144 0x820082820082820082820082820082820082 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 144 (maskSub _ valid)) = 29 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (52 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  have hm : (List.range 144).all (fun i =>
      decide ((0x820082820082820082820082820082820082 : ℕ).testBit i = true →
        (0x820082820082820082 : ℕ).testBit (i % 72) = true)) = true := by decide +kernel
  refine Level72A.trace_eq.ge.trans (fullTrace_of_dvd (by decide) ?_ (by decide))
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_maskSub, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  exact of_decide_eq_true (List.all_eq_true.mp hm _ (List.mem_range.mpr (ZMod.val_lt _)))
    (mem_maskSub.mp hu)

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 144 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 144 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 4), (3, 2)] 4 24
    (by decide +kernel) (by decide +kernel)

theorem job : ((144,0x820082820082820082820082820082820082,24),5) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 144 (maskSub _ valid) :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Level144H24

/-- The scan has no further trace tests at level 72. -/
theorem level72 {m s p : ℕ} (h : ((72,m,s),p) ∈ traceJobs) :
    ∃ hv : validB 72 m = true, TraceTest h hv ∧ both 72 (maskSub _ hv) := by
  have cases72 : (traceJobs.filter fun j => j.1.1 == 72) =
      [((72,0x800000002800000002,4),5), ((72,0x800020000000080002,4),5),
       ((72,0x800080000000020002,4),5), ((72,0x820082820082820082,12),5),
       ((72,0x8000a00028000a0002,8),5)] := by decide +kernel
  have hj : ((72,m,s),p) ∈ traceJobs.filter (fun j => j.1.1 == 72) :=
    List.mem_filter.mpr ⟨h, rfl⟩
  rw [cases72] at hj
  simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hj
  rcases hj with ⟨⟨_,rfl,rfl⟩,rfl⟩ | ⟨⟨_,rfl,rfl⟩,rfl⟩ | ⟨⟨_,rfl,rfl⟩,rfl⟩ |
    ⟨⟨_,rfl,rfl⟩,rfl⟩ | ⟨⟨_,rfl,rfl⟩,rfl⟩
  · exact ⟨Level72H4A.valid, Level72H4A.trace_test, Level72H4A.both_modular⟩
  · exact ⟨Level72H4B.valid, Level72H4B.trace_test, Level72H4B.both_modular⟩
  · exact ⟨Level72H4C.valid, Level72H4C.trace_test, Level72H4C.both_modular⟩
  · exact ⟨Level72A.valid, Level72A.trace_test, Level72A.both_modular⟩
  · exact ⟨Level72B.valid, Level72B.trace_test, Level72B.both_modular⟩

#print axioms level72

end Paper60.OggPort.Scan.Five
