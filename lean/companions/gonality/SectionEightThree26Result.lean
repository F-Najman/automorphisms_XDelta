import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightThreeLevel26
import SectionEightThree26Expansion

/-! # Hecke trace and modularity at level 26 for subgroup 0x2000002 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Three.Level26
open Mixed FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

theorem valid : validB 26 0x2000002 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 26 (maskSub _ valid)) = 10 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 10) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 1) valid e (w i) 1 (shift 1 1) (shift 1 0)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 10) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 26) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.Paired.quad_cusp (partner := id) Eisen.Paired.three26
    ⟨rows, fun _ => rfl, fun t => by simp [Eisen.dilate], fun _ => rfl,
      atInfinity i, atZero i⟩

theorem trace_eq : fullTrace (maskSub _ valid) 3 (by decide) = 28 := by
  have h := Eisen.span_at_prime (p := 3) (b := 42) (tr := 28) valid (by decide) 9 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (102752 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 26 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 26 (maskSub _ valid)) :=
  uniform_cm valid (by decide) (by decide)
    (Small69.cand_small (fs := [(2, 1), (13, 1)]) (Fac69.facB_sound (by decide +kernel))
      (by decide) (by decide +kernel)) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 26 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 26 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 26 (maskSub _ valid)), IsFourierModular 26 (maskSub _ valid) ι a :=
  modular_at_prime (p := 3) valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Three.Level26
