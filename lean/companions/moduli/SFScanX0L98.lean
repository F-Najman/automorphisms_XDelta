import SFScanTrace
import SFScanTraceMem
import SectionEightThreeTrace
import SectionEightThreeCusp
import SFScanLevel98
import SFScanX0L98Exp
import SFScanX0L98Hecke

/-! # X0L98: the scan of §§7–8 finds no witness on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (s1, generated)

Manuscript `main.tex` at `fd7834f`, l. 574–585: this curve is one of the 87 left by the scan. We certify
the BOUNDED FAILURE `¬ ScanOK` (`xdelta.m`, good `ℓ ≤ 37`, `q ≤ 60`): `S_ℓ ≤ (ℓ+1)²` at every good
prime `ℓ ≤ 37` (exact traces from a quadratic Eisenstein basis), so a) and b) fail, and c) fails by
`SFScanDef.not_condC_of_printed`. This is NOT `¬ Prop41` (no claim about primes `ℓ > 37`). -/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false
set_option linter.concreteInstances false

namespace Paper60.SFScan.X0L98
open Paper60.OggPort.Scan Paper60.OggPort.Scan.Mixed Paper60.IndependentWork.GenusEnumeration
open Paper60.RMScan

theorem valid : validB 98 0x2a2aa8aaa2aa8aaa2aa8aaa2a = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 98 (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid)) = 7 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 7) : Eisen.Invariant (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) e (w i) :=
  Eisen.invariant_cycle (r := 21) valid e (w i) 3 (shift 21 1) (shift 21 20)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 7) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 98) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := id) Paper60.SFScan.level98
    ⟨rows, fun _ => rfl, fun t => by simp [Eisen.dilate], fun _ => rfl,
      atInfinity i, atZero i⟩

/-- `S_3 = 16 ≤ 16 = (3+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace3 [Fact (Nat.Prime 3)] (hg : ¬ 3 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 3 hg = 16 := by
  have h := eisen_fullTrace_mem (K := 296) valid 3 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A3 hecke3
  rw [h, traceChecked3]
  norm_num

/-- `S_5 = 16 ≤ 36 = (5+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace5 [Fact (Nat.Prime 5)] (hg : ¬ 5 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 5 hg = 16 := by
  have h := eisen_fullTrace_mem (K := 296) valid 5 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A5 hecke5
  rw [h, traceChecked5]
  norm_num

/-- `S_11 = 40 ≤ 144 = (11+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace11 [Fact (Nat.Prime 11)] (hg : ¬ 11 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 11 hg = 40 := by
  have h := eisen_fullTrace_mem (K := 296) valid 11 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A11 hecke11
  rw [h, traceChecked11]
  norm_num

/-- `S_13 = 48 ≤ 196 = (13+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace13 [Fact (Nat.Prime 13)] (hg : ¬ 13 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 13 hg = 48 := by
  have h := eisen_fullTrace_mem (K := 296) valid 13 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A13 hecke13
  rw [h, traceChecked13]
  norm_num

/-- `S_17 = 112 ≤ 324 = (17+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace17 [Fact (Nat.Prime 17)] (hg : ¬ 17 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 17 hg = 112 := by
  have h := eisen_fullTrace_mem (K := 296) valid 17 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A17 hecke17
  rw [h, traceChecked17]
  norm_num

/-- `S_19 = 112 ≤ 400 = (19+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace19 [Fact (Nat.Prime 19)] (hg : ¬ 19 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 19 hg = 112 := by
  have h := eisen_fullTrace_mem (K := 296) valid 19 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A19 hecke19
  rw [h, traceChecked19]
  norm_num

/-- `S_23 = 160 ≤ 576 = (23+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace23 [Fact (Nat.Prime 23)] (hg : ¬ 23 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 23 hg = 160 := by
  have h := eisen_fullTrace_mem (K := 296) valid 23 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A23 hecke23
  rw [h, traceChecked23]
  norm_num

/-- `S_29 = 124 ≤ 900 = (29+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace29 [Fact (Nat.Prime 29)] (hg : ¬ 29 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 29 hg = 124 := by
  have h := eisen_fullTrace_mem (K := 296) valid 29 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A29 hecke29
  rw [h, traceChecked29]
  norm_num

/-- `S_31 = 192 ≤ 1024 = (31+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace31 [Fact (Nat.Prime 31)] (hg : ¬ 31 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 31 hg = 192 := by
  have h := eisen_fullTrace_mem (K := 296) valid 31 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A31 hecke31
  rw [h, traceChecked31]
  norm_num

/-- `S_37 = 284 ≤ 1444 = (37+1)²` on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a` (exact). -/
theorem trace37 [Fact (Nat.Prime 37)] (hg : ¬ 37 ∣ 98) :
    fullTrace (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) 37 hg = 284 := by
  have h := eisen_fullTrace_mem (K := 296) valid 37 hg (by decide) e w cuspidal invariant
    (by rw [genus]) q expanded degrees (by decide) W (by decide : (76832 : ℤ) ≠ 0) pivots
    A37 hecke37
  rw [h, traceChecked37]
  norm_num

theorem printed_mem : (98, 0x2a2aa8aaa2aa8aaa2aa8aaa2a) ∈ printed := by decide +kernel

/-- **Bounded failure of the scan** on `X_Δ(98)`, `Δ` = mask `0x2a2aa8aaa2aa8aaa2aa8aaa2a`: `¬ ScanOK` (not `¬ Prop41`). -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 98 (maskSub 0x2a2aa8aaa2aa8aaa2aa8aaa2a valid) := by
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

end Paper60.SFScan.X0L98

#print axioms Paper60.SFScan.X0L98.scan_fails
