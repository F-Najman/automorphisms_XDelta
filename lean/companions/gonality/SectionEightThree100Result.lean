import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightThreeMulti100
import SectionEightThree100Expansion

/-! # Hecke trace and modularity at level 100 for subgroup 0x80a0280a0280a0280a0280a02 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three.Level100
open Mixed FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 100 0x80a0280a0280a0280a0280a02 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 100 (maskSub _ valid)) = 13 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 13) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 10) valid e (w i) 9 (shift 10 1) (shift 10 9)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 13) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 100) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp Eisen.fiberLevel100 rows (grouped i)
    (atInfinity i) (atZero i)

theorem trace_eq : fullTrace (maskSub _ valid) 3 (by decide) = 28 := by
  have h := Eisen.span_at_prime (p := 3) (b := 60) (tr := 28) valid (by decide) 67 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (3600000 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 100 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 100 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 2), (5, 2)] 0 20
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 100 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 100 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 100 (maskSub _ valid)), IsFourierModular 100 (maskSub _ valid) ι a :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Three.Level100
