import SectionEightFive72CResult
import SectionEightInertTransfer

/-! # The order-24 group at level 144

The trace lower bound at 72 is exactly the threshold. Doubling the
degeneracy index leaves a positive summand unused at level 144.
-/

set_option autoImplicit false
set_option maxHeartbeats 12800000
set_option maxRecDepth 18000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Five.Level144
open IndependentWork.GenusEnumeration SectionSeven Three AlgebraicCurve ModularCurve

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem valid : validB 144 0x880022880022880022880022880022880022 = true := by decide +kernel

theorem genus : Analytic.genus (gammaDelta 144 (maskSub _ valid)) = 29 := by
  rw [← Kernel.genusB_eq valid]
  decide +kernel

theorem strict : 36 < fullTrace (maskSub _ valid) 5 (by decide) := by
  refine lt_of_le_of_lt Level72C.trace_bound (Inert.strict_raise (by decide) ?_
    (lt_of_lt_of_le (by norm_num) Level72C.trace_bound))
  intro x hx
  rw [mem_maskSub, ZMod.unitsMap_val, ZMod.cast_eq_val, ZMod.val_natCast]
  have hc : ∀ u : ZMod 144, (0x880022880022880022880022880022880022 : ℕ).testBit u.val = true →
      (0x880022880022880022 : ℕ).testBit (u.val % 72) = true := by decide +kernel
  exact hc x (mem_maskSub.mp hx)

theorem small_cm :
    2 * Module.finrank ℂ (cmSubspaceDelta 144 (maskSub _ valid)) + 1 <
      Analytic.genus (gammaDelta 144 (maskSub _ valid)) :=
  individual_cm valid (by decide) (by decide) [(2,4),(3,2)] 4 24
    (by decide +kernel) (by decide +kernel)

theorem modular :
    (∀ u : Analytic.Aut (gammaDelta 144 (maskSub _ valid)), Analytic.IsModular u) ∧
    ∀ (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
      (a : xHFunctionFieldBar 144 (maskSub _ valid) ≃ₐ[AlgebraicClosure ℚ]
        xHFunctionFieldBar 144 (maskSub _ valid)),
      IsFourierModular 144 (maskSub _ valid) ι a :=
  modular_at_prime (p := 5) valid (by decide) (by rw [genus]; decide) small_cm
    (lt_of_le_of_lt (by norm_num) strict)

#print axioms strict
#print axioms modular

end Paper60.OggPort.Scan.Five.Level144
