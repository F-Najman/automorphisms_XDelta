import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightFiveMulti72
import SectionEightInert72IExpansion

/-! # Hecke trace at level 72 for subgroup 0x800002800002800002 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Inert.Level72I
open Mixed Three Five FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

local instance : Fact (Nat.Prime 23) := ⟨by decide⟩

theorem valid : validB 72 0x800002800002800002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 72 (maskSub _ valid)) = 25 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 8) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 3) valid e (w i) 25 (shift 3 1) (shift 3 2)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 8) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 72) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.periods72
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.fibers72 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

theorem trace_bound : (304 : ℝ) ≤ fullTrace (maskSub _ valid) 23 (by decide) := by
  have h := Eisen.span_at_prime (p := 23) (b := 96) (tr := 304) valid (by decide) 47 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (829440 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.1

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_bound

end Paper60.OggPort.Scan.Inert.Level72I
