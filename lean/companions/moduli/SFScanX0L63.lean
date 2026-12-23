import SFScanTrace
import SFScanInvariance
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanMulti63
import SFScanX0L63Exp
import SFScanX0L63Hecke

/-! # X0L63: the scan of §§7–8 finds no witness on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.X0L63
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 63 0x6cb4db65a6db2d36 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 63 (maskSub 0x6cb4db65a6db2d36 valid)) = 5 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 5) : Eisen.Invariant (maskSub 0x6cb4db65a6db2d36 valid) e (w i) :=
  Eisen.sfInvariantTwo valid e (w i) 2 5 generates
    (shift 6 1) (shift 6 5) (shift 18 6) (shift 18 12)
    cycle1 cycle2 rotates1 rotates2 (weights i)

theorem cuspidal (i : Fin 5) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 63) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.sfPeriods63
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.sfFibers63 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

/-- `S_2 = 9 ≤ 9 = (2+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 2 hg = 9 := by
  have h := eisen_fullTrace (K := 185) valid 2 hg 32 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A2 hecke2 D2 diamond2
  rw [h, traceChecked2]
  norm_num

/-- `S_5 = 36 ≤ 36 = (5+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 5 hg = 36 := by
  have h := eisen_fullTrace (K := 185) valid 5 hg 38 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A5 hecke5 D5 diamond5
  rw [h, traceChecked5]
  norm_num

/-- `S_11 = 72 ≤ 144 = (11+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 11 hg = 72 := by
  have h := eisen_fullTrace (K := 185) valid 11 hg 23 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A11 hecke11 D11 diamond11
  rw [h, traceChecked11]
  norm_num

/-- `S_13 = 20 ≤ 196 = (13+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 13 hg = 20 := by
  have h := eisen_fullTrace (K := 185) valid 13 hg 34 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A13 hecke13 D13 diamond13
  rw [h, traceChecked13]
  norm_num

/-- `S_17 = 132 ≤ 324 = (17+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 17 hg = 132 := by
  have h := eisen_fullTrace (K := 185) valid 17 hg 26 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A17 hecke17 D17 diamond17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 80 ≤ 400 = (19+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 19 hg = 80 := by
  have h := eisen_fullTrace (K := 185) valid 19 hg 10 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A19 hecke19 D19 diamond19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 24 ≤ 576 = (23+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 23 hg = 24 := by
  have h := eisen_fullTrace (K := 185) valid 23 hg 11 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A23 hecke23 D23 diamond23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 12 ≤ 900 = (29+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 29 hg = 12 := by
  have h := eisen_fullTrace (K := 185) valid 29 hg 50 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A29 hecke29 D29 diamond29
  rw [h, traceChecked29]
  norm_num

/-- `S_31 = 32 ≤ 1024 = (31+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 31 hg = 32 := by
  have h := eisen_fullTrace (K := 185) valid 31 hg 61 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A31 hecke31 D31 diamond31
  rw [h, traceChecked31]
  norm_num

/-- `S_37 = 116 ≤ 1444 = (37+1)²` on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 63) :
    fullTrace (maskSub 0x6cb4db65a6db2d36 valid) 37 hg = 116 := by
  have h := eisen_fullTrace (K := 185) valid 37 hg 46 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (31752 : ℤ) ≠ 0) pivots
    A37 hecke37 D37 diamond37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (63, 0x6cb4db65a6db2d36) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(63)`, `Δ` = mask `0x6cb4db65a6db2d36`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 63 (maskSub 0x6cb4db65a6db2d36 valid) := by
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
  · exact absurd (by norm_num) hg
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

end Paper60.SFScan.X0L63

#print axioms Paper60.SFScan.X0L63.scan_fails
