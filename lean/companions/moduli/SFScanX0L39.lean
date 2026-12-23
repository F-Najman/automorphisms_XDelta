import SFScanTrace
import SFScanTraceMem
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanMulti39
import SFScanX0L39Exp
import SFScanX0L39Hecke

/-! # X0L39: the scan of §§7–8 finds no witness on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.X0L39
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 39 0x6db2db4db6 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 39 (maskSub 0x6db2db4db6 valid)) = 3 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 3) : Eisen.Invariant (maskSub 0x6db2db4db6 valid) e (w i) :=
  Eisen.invariant_cycle (r := 12) valid e (w i) 2 (shift 12 1) (shift 12 11)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 3) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 39) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.sfPeriods39
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.sfFibers39 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

/-- `S_2 = 7 ≤ 9 = (2+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 2 hg = 7 := by
  have h := eisen_fullTrace_mem (K := 111) valid 2 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A2 hecke2
  rw [h, traceChecked2]
  norm_num

/-- `S_5 = 20 ≤ 36 = (5+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 5 hg = 20 := by
  have h := eisen_fullTrace_mem (K := 111) valid 5 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A5 hecke5
  rw [h, traceChecked5]
  norm_num

/-- `S_7 = 32 ≤ 64 = (7+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 7 hg = 32 := by
  have h := eisen_fullTrace_mem (K := 111) valid 7 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A7 hecke7
  rw [h, traceChecked7]
  norm_num

/-- `S_11 = 24 ≤ 144 = (11+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 11 hg = 24 := by
  have h := eisen_fullTrace_mem (K := 111) valid 11 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A11 hecke11
  rw [h, traceChecked11]
  norm_num

/-- `S_17 = 76 ≤ 324 = (17+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 17 hg = 76 := by
  have h := eisen_fullTrace_mem (K := 111) valid 17 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A17 hecke17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 16 ≤ 400 = (19+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 19 hg = 16 := by
  have h := eisen_fullTrace_mem (K := 111) valid 19 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A19 hecke19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 32 ≤ 576 = (23+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 23 hg = 32 := by
  have h := eisen_fullTrace_mem (K := 111) valid 23 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A23 hecke23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 108 ≤ 900 = (29+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 29 hg = 108 := by
  have h := eisen_fullTrace_mem (K := 111) valid 29 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A29 hecke29
  rw [h, traceChecked29]
  norm_num

/-- `S_31 = 64 ≤ 1024 = (31+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 31 hg = 64 := by
  have h := eisen_fullTrace_mem (K := 111) valid 31 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A31 hecke31
  rw [h, traceChecked31]
  norm_num

/-- `S_37 = 76 ≤ 1444 = (37+1)²` on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 39) :
    fullTrace (maskSub 0x6db2db4db6 valid) 37 hg = 76 := by
  have h := eisen_fullTrace_mem (K := 111) valid 37 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (36504 : ℤ) ≠ 0) pivots
    A37 hecke37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (39, 0x6db2db4db6) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(39)`, `Δ` = mask `0x6db2db4db6`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 39 (maskSub 0x6db2db4db6 valid) := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace2 hg).le.trans (by norm_num)
  · exact absurd (by norm_num) hg
  · exact absurd hℓ.out (by norm_num)
  · exact (trace5 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace7 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace11 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd (by norm_num) hg
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace17 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace19 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace23 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace29 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace31 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace37 hg).le.trans (by norm_num)

end Paper60.SFScan.X0L39

#print axioms Paper60.SFScan.X0L39.scan_fails
