import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightFiveMulti72
import SectionEightFive72CExpansion

/-! # Hecke trace at level 72 for subgroup 0x880022880022880022 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five.Level72C
open Mixed Three FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem valid : validB 72 0x880022880022880022 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 72 (maskSub _ valid)) = 13 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 7) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 6) valid e (w i) 5 (shift 6 1) (shift 6 5)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 7) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 72) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.periods72
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.fibers72 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

theorem trace_bound : (36 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  have h := Eisen.span_at_prime (p := 5) (b := 48) (tr := 36) valid (by decide) 29 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (82944 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.1

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_bound

end Paper60.OggPort.Scan.Five.Level72C
