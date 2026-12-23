import SectionEightFiveCM96
import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightFiveMulti96
import SectionEightFive96AExpansion

/-! # Hecke trace and modularity at level 96 for subgroup 0x802802802802802802802802 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five.Level96A
open Mixed Three FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem valid : validB 96 0x802802802802802802802802 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 96 (maskSub _ valid)) = 17 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 8) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 8) valid e (w i) 11 (shift 8 1) (shift 8 7)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 8) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 96) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp Eisen.fiberLevel96 rows (grouped i)
    (atInfinity i) (atZero i)

theorem trace_bound : (40 : ℝ) ≤ fullTrace (maskSub _ valid) 5 (by decide) := by
  have h := Eisen.span_at_prime (p := 5) (b := 64) (tr := 40) valid (by decide) 77 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (73728 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.1

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 96 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 96 (maskSub _ valid)) :=
  cm96A valid

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 96 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 96 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 96 (maskSub _ valid)), IsFourierModular 96 (maskSub _ valid) ι a :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm
    (lt_of_lt_of_le (by norm_num) trace_bound)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_bound
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Five.Level96A
