import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightThreeLevel32
import SectionEightThree32Expansion

/-! # Hecke trace and modularity at level 32 for subgroup 0x80000002 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three.Level32
open Mixed FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 32 0x80000002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 32 (maskSub _ valid)) = 17 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 17) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 1) valid e (w i) 1 (shift 1 1) (shift 1 0)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 17) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 32) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := id) Eisen.Paired.three32
    ⟨rows, fun _ => rfl, fun t => by simp [Eisen.dilate], fun _ => rfl,
      atInfinity i, atZero i⟩

theorem trace_eq : fullTrace (maskSub _ valid) 3 (by decide) = 48 := by
  have h := Eisen.span_at_prime (p := 3) (b := 64) (tr := 48) valid (by decide) 11 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (40960 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 32 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 32 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 5)] 1 2
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 32 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 32 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 32 (maskSub _ valid)), IsFourierModular 32 (maskSub _ valid) ι a :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Three.Level32
