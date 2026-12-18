import SectionEightMixedTrace
import SectionEightMixed39BExpansion

/-! # Hecke trace and modularity at level 39 for subgroup 0x4822c34412 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Mixed.Level39B
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 39 0x4822c34412 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 39 (maskSub _ valid)) = 5 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 5) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 6) valid e (w i) 4 (shift 6 1) (shift 6 5)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 5) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 39) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := shift 6 3) Eisen.Paired.level39
    ⟨rows, involution, paired, pairedWeights i, atInfinity i, atZero i⟩

theorem trace_eq : fullTrace (maskSub _ valid) 2 (by decide) = 13 := by
  have h := Eisen.span_trace (b := 19) (tr := 13) valid (by decide) 20 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (6084 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 39 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 39 (maskSub _ valid)) :=
  cm_checked valid (by decide) (by decide) [(3, 1), (13, 1)] 12
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 39 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 39 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 39 (maskSub _ valid)), IsFourierModular 39 (maskSub _ valid) ι a :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Mixed.Level39B
