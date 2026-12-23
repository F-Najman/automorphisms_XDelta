import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightThreeMulti56
import SectionEightThree56AExpansion

/-! # Hecke trace and modularity at level 56 for subgroup 0x80828282828202 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three.Level56A
open Mixed FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 56 0x80828282828202 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 56 (maskSub _ valid)) = 11 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 11) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 6) valid e (w i) 17 (shift 6 1) (shift 6 5)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 11) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 56) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp Eisen.fiberLevel56 rows (grouped i)
    (atInfinity i) (atZero i)

theorem trace_eq : fullTrace (maskSub _ valid) 3 (by decide) = 40 := by
  have h := Eisen.span_at_prime (p := 3) (b := 32) (tr := 40) valid (by decide) 19 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (50176 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 56 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 56 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (7, 1)] 0 12
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 56 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 56 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 56 (maskSub _ valid)), IsFourierModular 56 (maskSub _ valid) ι a :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Three.Level56A
