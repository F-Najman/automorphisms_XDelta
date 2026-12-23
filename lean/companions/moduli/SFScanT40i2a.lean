import SFScanTrace
import SFScanInvariance
import SFScanTraceMem
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanMulti40
import SFScanT40i2aExp
import SFScanT40i2aHecke

/-! # T40i2a: the scan of §§7–8 finds no witness on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.T40i2a
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 40 0x80a0280a02 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 40 (maskSub 0x80a0280a02 valid)) = 5 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 5) : Eisen.Invariant (maskSub 0x80a0280a02 valid) e (w i) :=
  Eisen.sfInvariantTwo valid e (w i) 9 11 generates
    (shift 2 1) (shift 2 1) (shift 4 2) (shift 4 2)
    cycle1 cycle2 rotates1 rotates2 (weights i)

theorem cuspidal (i : Fin 5) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 40) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.sfPeriods40
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.sfFibers40 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

/-- `S_3 = 16 ≤ 16 = (3+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace3 [Fact (Nat.Prime 3)] (hg : ¬ 3 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 3 hg = 16 := by
  have h := eisen_fullTrace (K := 259) valid 3 hg 27 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A3 hecke3 D3 diamond3
  rw [h, traceChecked3]
  norm_num

/-- `S_7 = 32 ≤ 64 = (7+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 7 hg = 32 := by
  have h := eisen_fullTrace (K := 259) valid 7 hg 23 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A7 hecke7 D7 diamond7
  rw [h, traceChecked7]
  norm_num

/-- `S_11 = 48 ≤ 144 = (11+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 11 hg = 48 := by
  have h := eisen_fullTrace_mem (K := 259) valid 11 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A11 hecke11
  rw [h, traceChecked11]
  norm_num

/-- `S_13 = 44 ≤ 196 = (13+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 13 hg = 44 := by
  have h := eisen_fullTrace (K := 259) valid 13 hg 37 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A13 hecke13 D13 diamond13
  rw [h, traceChecked13]
  norm_num

/-- `S_17 = 76 ≤ 324 = (17+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 17 hg = 76 := by
  have h := eisen_fullTrace (K := 259) valid 17 hg 33 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A17 hecke17 D17 diamond17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 80 ≤ 400 = (19+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 19 hg = 80 := by
  have h := eisen_fullTrace_mem (K := 259) valid 19 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A19 hecke19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 96 ≤ 576 = (23+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 23 hg = 96 := by
  have h := eisen_fullTrace (K := 259) valid 23 hg 7 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A23 hecke23 D23 diamond23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 84 ≤ 900 = (29+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 29 hg = 84 := by
  have h := eisen_fullTrace_mem (K := 259) valid 29 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A29 hecke29
  rw [h, traceChecked29]
  norm_num

/-- `S_31 = 96 ≤ 1024 = (31+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 31 hg = 96 := by
  have h := eisen_fullTrace_mem (K := 259) valid 31 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A31 hecke31
  rw [h, traceChecked31]
  norm_num

/-- `S_37 = 76 ≤ 1444 = (37+1)²` on `X_Δ(40)`, `Δ` = mask `0x80a0280a02` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 40) :
    fullTrace (maskSub 0x80a0280a02 valid) 37 hg = 76 := by
  have h := eisen_fullTrace (K := 259) valid 37 hg 13 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (25600 : ℤ) ≠ 0) pivots
    A37 hecke37 D37 diamond37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (40, 0x80a0280a02) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(40)`, `Δ` = mask `0x80a0280a02`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 40 (maskSub 0x80a0280a02 valid) := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd (by norm_num) hg
  · exact (trace3 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd (by norm_num) hg
  · exact absurd hℓ.out (by norm_num)
  · exact (trace7 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace11 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace13 hg).le.trans (by norm_num)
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

end Paper60.SFScan.T40i2a

#print axioms Paper60.SFScan.T40i2a.scan_fails
