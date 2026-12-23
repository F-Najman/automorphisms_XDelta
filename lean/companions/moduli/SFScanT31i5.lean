import SFScanTrace
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanLevel31
import SFScanT31i5Exp
import SFScanT31i5Hecke

/-! # T31i5: the scan of §§7–8 finds no witness on `X_Δ(31)`, `Δ` = mask `0x46000062` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.T31i5
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 31 0x46000062 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 31 (maskSub 0x46000062 valid)) = 6 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 6) : Eisen.Invariant (maskSub 0x46000062 valid) e (w i) :=
  Eisen.invariant_cycle (r := 3) valid e (w i) 5 (shift 3 1) (shift 3 2)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 6) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 31) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := id) Paper60.SFScan.level31
    ⟨rows, fun _ => rfl, fun t => by simp [Eisen.dilate], fun _ => rfl,
      atInfinity i, atZero i⟩

/-- `S_2 = 9 ≤ 9 = (2+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 2 hg = 9 := by
  have h := eisen_fullTrace (K := 222) valid 2 hg 16 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A2 hecke2 D2 diamond2
  rw [h, traceChecked2]
  norm_num

/-- `S_3 = 16 ≤ 16 = (3+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace3 [Fact (Nat.Prime 3)] (hg : ¬ 3 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 3 hg = 16 := by
  have h := eisen_fullTrace (K := 222) valid 3 hg 21 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A3 hecke3 D3 diamond3
  rw [h, traceChecked3]
  norm_num

/-- `S_5 = 16 ≤ 36 = (5+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 5 hg = 16 := by
  have h := eisen_fullTrace (K := 222) valid 5 hg 25 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A5 hecke5 D5 diamond5
  rw [h, traceChecked5]
  norm_num

/-- `S_7 = 54 ≤ 64 = (7+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 7 hg = 54 := by
  have h := eisen_fullTrace (K := 222) valid 7 hg 9 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A7 hecke7 D7 diamond7
  rw [h, traceChecked7]
  norm_num

/-- `S_11 = 64 ≤ 144 = (11+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 11 hg = 64 := by
  have h := eisen_fullTrace (K := 222) valid 11 hg 17 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A11 hecke11 D11 diamond11
  rw [h, traceChecked11]
  norm_num

/-- `S_13 = 66 ≤ 196 = (13+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 13 hg = 66 := by
  have h := eisen_fullTrace (K := 222) valid 13 hg 12 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A13 hecke13 D13 diamond13
  rw [h, traceChecked13]
  norm_num

/-- `S_17 = 64 ≤ 324 = (17+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 17 hg = 64 := by
  have h := eisen_fullTrace (K := 222) valid 17 hg 11 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A17 hecke17 D17 diamond17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 110 ≤ 400 = (19+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 19 hg = 110 := by
  have h := eisen_fullTrace (K := 222) valid 19 hg 18 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A19 hecke19 D19 diamond19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 176 ≤ 576 = (23+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 23 hg = 176 := by
  have h := eisen_fullTrace (K := 222) valid 23 hg 27 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A23 hecke23 D23 diamond23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 290 ≤ 900 = (29+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 29 hg = 290 := by
  have h := eisen_fullTrace (K := 222) valid 29 hg 15 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A29 hecke29 D29 diamond29
  rw [h, traceChecked29]
  norm_num

/-- `S_37 = 44 ≤ 1444 = (37+1)²` on `X_Δ(31)`, `Δ` = mask `0x46000062` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 31) :
    fullTrace (maskSub 0x46000062 valid) 37 hg = 44 := by
  have h := eisen_fullTrace (K := 222) valid 37 hg 26 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (23064 : ℤ) ≠ 0) pivots
    A37 hecke37 D37 diamond37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (31, 0x46000062) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(31)`, `Δ` = mask `0x46000062`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 31 (maskSub 0x46000062 valid) := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace2 hg).le.trans (by norm_num)
  · exact (trace3 hg).le.trans (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace5 hg).le.trans (by norm_num)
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
  · exact absurd (by norm_num) hg
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact (trace37 hg).le.trans (by norm_num)

end Paper60.SFScan.T31i5

#print axioms Paper60.SFScan.T31i5.scan_fails
