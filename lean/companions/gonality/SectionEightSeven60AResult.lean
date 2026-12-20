import SectionEightThreeTrace
import SectionEightThreeCM
import SectionEightSevenMulti60
import SectionEightSeven60AExpansion

/-! # Hecke trace and modularity at level 60 for subgroup 0x802802000802802 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 12800000
set_option maxRecDepth 14000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Seven.Level60A
open Mixed Three Five FullScanWork
open IndependentWork.GenusEnumeration SectionSeven
open AlgebraicCurve ModularCurve

local instance : Fact (Nat.Prime 7) := ⟨by decide⟩

theorem valid : validB 60 0x802802000802802 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 60 (maskSub _ valid)) = 15 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem invariant (i : Fin 15) : Eisen.Invariant (maskSub _ valid) e (w i) :=
  Eisen.invariant_cycle (r := 4) valid e (w i) 13 (shift 4 1) (shift 4 3)
    generates cycle rotates (weights i)

theorem cuspidal (i : Fin 15) : Eisen.quad e (w i) ∈ ModularForm.cuspFormSubmodule _ _ := by
  let : Nontrivial (ZMod 60) := ⟨⟨0, 1, by decide⟩⟩
  exact Eisen.fiber_cusp_of_rows Eisen.periods60
    (fun t => ⟨(rows t).1, (rows t).2.1, Eisen.fibers60 _ (rows t).2.2⟩)
    (grouped i) (atInfinity i) (atZero i)

theorem trace_eq : fullTrace (maskSub _ valid) 7 (by decide) = 80 := by
  have h := Eisen.span_at_prime (p := 7) (b := 48) (tr := 80) valid (by decide) 43 (by decide)
    (by decide +kernel) e w cuspidal invariant q expanded degrees degree_bound W A D
    (by decide : (691200 : ℤ) ≠ 0) pivots heckeChecked diamondChecked
    (by rw [traceChecked]; norm_num)
  exact h.2 (by rw [Eisen.dimension, genus])

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 60 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 60 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2, 2), (3, 1), (5, 1)] 0 8
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 60 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 60 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 60 (maskSub _ valid)), IsFourierModular 60 (maskSub _ valid) ι a :=
  modular_at_prime (p := 7) valid (by decide) (by rw [genus]; decide) small_cm
    (by rw [trace_eq]; norm_num)

#print axioms valid
#print axioms genus
#print axioms invariant
#print axioms cuspidal
#print axioms trace_eq
#print axioms small_cm
#print axioms modular

end Paper60.OggPort.Scan.Seven.Level60A
