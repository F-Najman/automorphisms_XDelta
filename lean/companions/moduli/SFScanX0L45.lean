import SFScanTrace
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanMulti45
import SFScanX0L45Exp
import SFScanX0L45Hecke

/-! # X0L45: the scan of §§7–8 finds no witness on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.X0L45
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 45 0x1a65b4cb6996 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 45 (maskSub 0x1a65b4cb6996 valid)) = 3 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 3) : Eisen.Invariant (maskSub 0x1a65b4cb6996 valid) e (w i) :=
  Eisen.invariant_cycle (r := 12) valid e (w i) 2 (shift 12 1) (shift 12 11)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 3) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 45) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.sfPeriods45
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.sfFibers45 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

/-- `S_2 = 3 ≤ 9 = (2+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 2 hg = 3 := by
  have h := eisen_fullTrace (K := 111) valid 2 hg 23 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A2 hecke2 D2 diamond2
  rw [h, traceChecked2]
  norm_num

/-- `S_7 = 0 ≤ 64 = (7+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 7 hg = 0 := by
  have h := eisen_fullTrace (K := 111) valid 7 hg 13 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A7 hecke7 D7 diamond7
  rw [h, traceChecked7]
  norm_num

/-- `S_11 = 48 ≤ 144 = (11+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 11 hg = 48 := by
  have h := eisen_fullTrace (K := 111) valid 11 hg 41 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A11 hecke11 D11 diamond11
  rw [h, traceChecked11]
  norm_num

/-- `S_13 = 12 ≤ 196 = (13+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 13 hg = 12 := by
  have h := eisen_fullTrace (K := 111) valid 13 hg 7 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A13 hecke13 D13 diamond13
  rw [h, traceChecked13]
  norm_num

/-- `S_17 = 12 ≤ 324 = (17+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 17 hg = 12 := by
  have h := eisen_fullTrace (K := 111) valid 17 hg 8 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A17 hecke17 D17 diamond17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 48 ≤ 400 = (19+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 19 hg = 48 := by
  have h := eisen_fullTrace (K := 111) valid 19 hg 19 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A19 hecke19 D19 diamond19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 0 ≤ 576 = (23+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 23 hg = 0 := by
  have h := eisen_fullTrace (K := 111) valid 23 hg 2 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A23 hecke23 D23 diamond23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 12 ≤ 900 = (29+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 29 hg = 12 := by
  have h := eisen_fullTrace (K := 111) valid 29 hg 14 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A29 hecke29 D29 diamond29
  rw [h, traceChecked29]
  norm_num

/-- `S_31 = 0 ≤ 1024 = (31+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 31 hg = 0 := by
  have h := eisen_fullTrace (K := 111) valid 31 hg 16 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A31 hecke31 D31 diamond31
  rw [h, traceChecked31]
  norm_num

/-- `S_37 = 300 ≤ 1444 = (37+1)²` on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 45) :
    fullTrace (maskSub 0x1a65b4cb6996 valid) 37 hg = 300 := by
  have h := eisen_fullTrace (K := 111) valid 37 hg 28 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (16200 : ℤ) ≠ 0) pivots
    A37 hecke37 D37 diamond37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (45, 0x1a65b4cb6996) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(45)`, `Δ` = mask `0x1a65b4cb6996`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 45 (maskSub 0x1a65b4cb6996 valid) := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace2 hg).le.trans (by norm_num)
  · exact absurd (by norm_num) hg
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

end Paper60.SFScan.X0L45

#print axioms Paper60.SFScan.X0L45.scan_fails
