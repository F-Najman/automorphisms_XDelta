import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightThreeMulti40
import SectionEightThree40BExpansion

/-! # Hecke trace and modularity at level 40 for subgroup 0x8280820282 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three.Level40B
open Mixed FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 40 0x8280820282 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 40 (maskSub _ valid)) = 7 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 7) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 4) valid e (w i) 7 (shift 4 1) (shift 4 3)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 7) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 40) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp Eisen.fiberLevel40 rows (grouped i)
    (atInfinity i) (atZero i)

theorem trace_eq : fullTrace (maskSub _ valid) 3 (by decide) = 24 := by
  have h := Eisen.span_at_prime (p := 3) (b := 24) (tr := 24) valid (by decide) 27 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (12800 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 40 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 40 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (5, 1)] 0 8
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 40 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 40 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 40 (maskSub _ valid)), IsFourierModular 40 (maskSub _ valid) ι a :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Three.Level40B
