import JointThree

/-! # The test at level 80 by transfer from level 40 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three.Level80
open IndependentWork.GenusEnumeration SectionSeven FullScanWork

theorem valid : validB 80 0x82808202828280820282 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 80 (maskSub _ valid)) = 15 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem trace_bound : (24 : ℝ) ≤ fullTrace (maskSub _ valid) 3 (by decide) := by
  have hm : (List.range 80).all (fun i =>
      decide ((0x82808202828280820282 : ℕ).testBit i = true →
        (0x8280820282 : ℕ).testBit (i % 40) = true)) = true := by decide +kernel
  refine Level40B.trace_eq.ge.trans (fullTrace_of_dvd (by decide) ?_ (by decide))
  rintro _ ⟨u,hu,rfl⟩
  rw [mem_maskSub, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  exact of_decide_eq_true (List.all_eq_true.mp hm _ (List.mem_range.mpr (ZMod.val_lt _)))
    (mem_maskSub.mp hu)

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 80 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 80 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 4), (5, 1)] 0 16
    (by decide +kernel) (by decide +kernel)

theorem job : ((80,0x82808202828280820282,16),3) ∈ traceJobs := by decide +kernel

theorem trace_test : TraceTest job valid :=
  lt_of_lt_of_le (by norm_num) trace_bound

theorem both_modular : both 80 (maskSub _ valid) :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm trace_test

end Paper60.OggPort.Scan.Three.Level80
