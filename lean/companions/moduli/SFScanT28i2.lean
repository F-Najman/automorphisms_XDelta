import SFScanTrace
import SFScanTraceMem
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanMulti28
import SFScanT28i2Exp
import SFScanT28i2Hecke

/-! # T28i2: the scan of §§7–8 finds no witness on `X_Δ(28)`, `Δ` = mask `0xa08020a` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.T28i2
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 28 0xa08020a = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 28 (maskSub 0xa08020a valid)) = 4 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 4) : Eisen.Invariant (maskSub 0xa08020a valid) e (w i) :=
  Eisen.invariant_cycle (r := 3) valid e (w i) 3 (shift 3 1) (shift 3 2)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 4) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 28) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.sfPeriods28
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.sfFibers28 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

/-- `S_3 = 8 ≤ 16 = (3+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace3 [Fact (Nat.Prime 3)] (hg : ¬ 3 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 3 hg = 8 := by
  have h := eisen_fullTrace_mem (K := 222) valid 3 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A3 hecke3
  rw [h, traceChecked3]
  norm_num

/-- `S_5 = 0 ≤ 36 = (5+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 5 hg = 0 := by
  have h := eisen_fullTrace (K := 222) valid 5 hg 17 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A5 hecke5 D5 diamond5
  rw [h, traceChecked5]
  norm_num

/-- `S_11 = 56 ≤ 144 = (11+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 11 hg = 56 := by
  have h := eisen_fullTrace (K := 222) valid 11 hg 23 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A11 hecke11 D11 diamond11
  rw [h, traceChecked11]
  norm_num

/-- `S_13 = 32 ≤ 196 = (13+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 13 hg = 32 := by
  have h := eisen_fullTrace (K := 222) valid 13 hg 13 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A13 hecke13 D13 diamond13
  rw [h, traceChecked13]
  norm_num

/-- `S_17 = 72 ≤ 324 = (17+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 17 hg = 72 := by
  have h := eisen_fullTrace (K := 222) valid 17 hg 5 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A17 hecke17 D17 diamond17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 8 ≤ 400 = (19+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 19 hg = 8 := by
  have h := eisen_fullTrace_mem (K := 222) valid 19 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A19 hecke19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 56 ≤ 576 = (23+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 23 hg = 56 := by
  have h := eisen_fullTrace (K := 222) valid 23 hg 11 (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A23 hecke23 D23 diamond23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 80 ≤ 900 = (29+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 29 hg = 80 := by
  have h := eisen_fullTrace_mem (K := 222) valid 29 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A29 hecke29
  rw [h, traceChecked29]
  norm_num

/-- `S_31 = 32 ≤ 1024 = (31+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 31 hg = 32 := by
  have h := eisen_fullTrace_mem (K := 222) valid 31 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A31 hecke31
  rw [h, traceChecked31]
  norm_num

/-- `S_37 = 80 ≤ 1444 = (37+1)²` on `X_Δ(28)`, `Δ` = mask `0xa08020a` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 28) :
    fullTrace (maskSub 0xa08020a valid) 37 hg = 80 := by
  have h := eisen_fullTrace_mem (K := 222) valid 37 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (3136 : ℤ) ≠ 0) pivots
    A37 hecke37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (28, 0xa08020a) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(28)`, `Δ` = mask `0xa08020a`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 28 (maskSub 0xa08020a valid) := by
  apply Paper60.SFScan.not_scanOK_of_trace_le printed_mem valid
  intro ℓ hℓ hg hl
  interval_cases ℓ
  · exact absurd hℓ.out (by norm_num)
  · exact absurd hℓ.out (by norm_num)
  · exact absurd (by norm_num) hg
  · exact (trace3 hg).le.trans (by norm_num)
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

end Paper60.SFScan.T28i2

#print axioms Paper60.SFScan.T28i2.scan_fails
