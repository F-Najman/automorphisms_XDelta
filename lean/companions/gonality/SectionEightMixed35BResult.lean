import SectionEightMixedTrace
import SectionEightMixed35BExpansion

/-! # Hecke trace and modularity at level 35 for subgroup 0x4a5090a52 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Mixed.Level35B
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 35 0x4a5090a52 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 35 (maskSub _ valid)) = 5 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 5) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 6) valid e (w i) 4 (shift 6 1) (shift 6 5)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 5) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 35) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := shift 6 3) Eisen.Paired.level35
    ⟨rows, involution, paired, pairedWeights i, atInfinity i, atZero i⟩

theorem trace_eq : fullTrace (maskSub _ valid) 2 (by decide) = 17 := by
  have h := Eisen.span_trace (b := 16) (tr := 17) valid (by decide) 18 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (19600 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 35 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 35 (maskSub _ valid)) :=
  cm35 _ (neg_one_mem_maskSub valid) (by rw [genus]; decide)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 35 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 35 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 35 (maskSub _ valid)), IsFourierModular 35 (maskSub _ valid) ι a :=
  modular_of_trace valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Mixed.Level35B
