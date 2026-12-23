import SectionEightMixedTrace
import SectionEightMixed57Level
import SectionEightMixedBalanced
import SectionEightMixed57BExpansion

/-! # Hecke trace and modularity at level 57 for subgroup 0x1a60a0132014196 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Mixed.Level57B
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 57 0x1a60a0132014196 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 57 (maskSub _ valid)) = 9 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 8) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 9) valid e (w i) 4 (shift 9 1) (shift 9 8)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 8) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 57) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.balanced_cusp Eisen.Paired.level57 rows aligned (balanced i)
    (atInfinity i) (atZero i)

theorem trace_bound : (13 : ℝ) ≤ fullTrace (maskSub _ valid) 2 (by decide) := by
  have h := Eisen.span_trace (b := 27) (tr := 13) valid (by decide) 29 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (77976 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.1

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 57 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 57 (maskSub _ valid)) :=
  cm_checked valid (by decide) (by decide) [(3, 1), (19, 1)] 18
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 57 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 57 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 57 (maskSub _ valid)), IsFourierModular 57 (maskSub _ valid) ι a :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm
    (lt_of_lt_of_le (by norm_num) trace_bound)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_bound
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Mixed.Level57B
