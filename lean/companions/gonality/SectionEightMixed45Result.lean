import SectionEightMixedTrace
import SectionEightMixed45Expansion

/-! # Hecke trace and modularity at level 45 for subgroup 0x1020140a0102 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Mixed.Level45
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 45 0x1020140a0102 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 45 (maskSub _ valid)) = 11 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 11) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 4) valid e (w i) 8 (shift 4 1) (shift 4 3)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 11) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 45) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := shift 4 2) Eisen.Paired.level45
    ⟨rows, involution, paired, pairedWeights i, atInfinity i, atZero i⟩

theorem trace_eq : fullTrace (maskSub _ valid) 2 (by decide) = 27 := by
  have h := Eisen.span_trace (b := 36) (tr := 27) valid (by decide) 23 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (16200 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 45 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 45 (maskSub _ valid)) :=
  cm_checked valid (by decide) (by decide) [(3, 2), (5, 1)] 8
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 45 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 45 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 45 (maskSub _ valid)), IsFourierModular 45 (maskSub _ valid) ι a :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Mixed.Level45
