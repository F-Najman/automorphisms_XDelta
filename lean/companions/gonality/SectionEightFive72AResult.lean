import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightFiveMulti72
import SectionEightFive72AExpansion

/-! # Hecke trace and modularity at level 72 for subgroup 0x820082820082820082 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five.Level72A
open Mixed Three FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem valid : validB 72 0x820082820082820082 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 72 (maskSub _ valid)) = 13 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 13) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 6) valid e (w i) 7 (shift 6 1) (shift 6 5)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 13) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 72) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.periods72
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.fibers72 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

theorem trace_eq : fullTrace (maskSub _ valid) 5 (by decide) = 52 := by
  have h := Eisen.span_at_prime (p := 5) (b := 48) (tr := 52) valid (by decide) 29 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (829440 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 72 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 72 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 3), (3, 2)] 2 12
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 72 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 72 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 72 (maskSub _ valid)), IsFourierModular 72 (maskSub _ valid) ι a :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Five.Level72A
