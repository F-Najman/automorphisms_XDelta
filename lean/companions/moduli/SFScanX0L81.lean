import SFScanTrace
import SFScanTraceMem
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanLevel81
import SFScanX0L81Exp
import SFScanX0L81Hecke

/-! # X0L81: the scan of §§7–8 finds no witness on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.X0L81
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 81 0x1b6db6db6db6db6db6db6 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 81 (maskSub 0x1b6db6db6db6db6db6db6 valid)) = 4 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 4) : Eisen.Invariant (maskSub 0x1b6db6db6db6db6db6db6 valid) e (w i) :=
  Eisen.invariant_cycle (r := 27) valid e (w i) 2 (shift 27 1) (shift 27 26)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 4) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 81) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := id) Paper60.SFScan.level81
    ⟨rows, fun _ => rfl, fun t => by simp [Eisen.dilate], fun _ => rfl,
      atInfinity i, atZero i⟩

/-- `S_2 = 6 ≤ 9 = (2+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace2 [Fact (Nat.Prime 2)] (hg : ¬ 2 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 2 hg = 6 := by
  have h := eisen_fullTrace_mem (K := 148) valid 2 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A2 hecke2
  rw [h, traceChecked2]
  norm_num

/-- `S_5 = 6 ≤ 36 = (5+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 5 hg = 6 := by
  have h := eisen_fullTrace_mem (K := 148) valid 5 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A5 hecke5
  rw [h, traceChecked5]
  norm_num

/-- `S_7 = 10 ≤ 64 = (7+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace7 [Fact (Nat.Prime 7)] (hg : ¬ 7 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 7 hg = 10 := by
  have h := eisen_fullTrace_mem (K := 148) valid 7 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A7 hecke7
  rw [h, traceChecked7]
  norm_num

/-- `S_11 = 24 ≤ 144 = (11+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 11 hg = 24 := by
  have h := eisen_fullTrace_mem (K := 148) valid 11 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A11 hecke11
  rw [h, traceChecked11]
  norm_num

/-- `S_13 = 52 ≤ 196 = (13+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 13 hg = 52 := by
  have h := eisen_fullTrace_mem (K := 148) valid 13 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A13 hecke13
  rw [h, traceChecked13]
  norm_num

/-- `S_17 = 54 ≤ 324 = (17+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 17 hg = 54 := by
  have h := eisen_fullTrace_mem (K := 148) valid 17 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A17 hecke17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 106 ≤ 400 = (19+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 19 hg = 106 := by
  have h := eisen_fullTrace_mem (K := 148) valid 19 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A19 hecke19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 24 ≤ 576 = (23+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 23 hg = 24 := by
  have h := eisen_fullTrace_mem (K := 148) valid 23 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A23 hecke23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 6 ≤ 900 = (29+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 29 hg = 6 := by
  have h := eisen_fullTrace_mem (K := 148) valid 29 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A29 hecke29
  rw [h, traceChecked29]
  norm_num

/-- `S_31 = 160 ≤ 1024 = (31+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 31 hg = 160 := by
  have h := eisen_fullTrace_mem (K := 148) valid 31 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A31 hecke31
  rw [h, traceChecked31]
  norm_num

/-- `S_37 = 340 ≤ 1444 = (37+1)²` on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 81) :
    fullTrace (maskSub 0x1b6db6db6db6db6db6db6 valid) 37 hg = 340 := by
  have h := eisen_fullTrace_mem (K := 148) valid 37 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (26244 : ℤ) ≠ 0) pivots
    A37 hecke37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (81, 0x1b6db6db6db6db6db6db6) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(81)`, `Δ` = mask `0x1b6db6db6db6db6db6db6`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 81 (maskSub 0x1b6db6db6db6db6db6db6 valid) := by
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

end Paper60.SFScan.X0L81

#print axioms Paper60.SFScan.X0L81.scan_fails
