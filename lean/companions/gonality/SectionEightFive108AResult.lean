import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightFiveMulti108
import SectionEightFive108AExpansion

/-! # Hecke trace and modularity at level 108 for subgroup 0x8000a00028000a00028000a0002 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five.Level108A
open Mixed Three FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem valid : validB 108 0x8000a00028000a00028000a0002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 108 (maskSub _ valid)) = 28 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 5) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 6) valid e (w i) 17 (shift 6 1) (shift 6 5)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 5) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 108) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.periods108
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.fibers108 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

theorem trace_bound : (45 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  have h := Eisen.span_at_prime (p := 5) (b := 108) (tr := 45) valid (by decide) 65 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (279936 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.1

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 108 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 108 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 2), (3, 3)] 6 12
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 108 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 108 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 108 (maskSub _ valid)), IsFourierModular 108 (maskSub _ valid) ι a :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm
    (lt_of_lt_of_le (by norm_num) trace_bound)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_bound
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Five.Level108A
