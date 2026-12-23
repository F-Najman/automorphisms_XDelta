import Paper60.OpusFour.Row38.Assembly
import L82SepGeneric

/-! # `PowerSeparates` at level 120 (Worker 2)

X = X_Δ(120), Δ = ⟨−1, 7, 71, 61⟩ (`OpusFour.Unramified120.Da` = Table 1 index 38), d = 13
(`OpusFour.Row38.d13`). Frobenius at `p = 13` separates `⟨13⟩`: `13 ∉ Δ`, `⟨13⟩ = ⟨d⟩` (twisted
case), `(T₁₃² − 4)(T₁₃² − 36) = 0` on `⟨13⟩ = 1` (`Row38.T13X_plus`) and `T₁₃ = 0` on
`⟨13⟩ = −1` (`Row38.T13X_minus`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Polynomial Paper60.OpusFour.Row38

theorem plusPoly_120 :
    plusPoly [2, -2, 6, -6] [] = ((X ^ 2 - 4) * (X ^ 2 - 36) : Polynomial ℤ) := by
  simp only [plusPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [map_neg, C_ofNat]
  ring

theorem powerSeparates_120 :
    PowerSeparates 120 Paper60.OpusFour.Unramified120.Da Paper60.OpusFour.Row38.d13 := by
  refine powerSeparates_of_cusp_tests (p := 13) d13 (by decide) (by decide) (by decide) true rfl
    [2, -2, 6, -6] [] (by decide) (by decide) delta_sq ?_ ?_
  · intro f hf
    rw [plusPoly_120]
    simp only [map_sub, map_mul, map_pow, map_ofNat, aeval_X]
    exact T13X_plus f hf
  · exact T13X_minus

end Paper60.Lemma82

#print axioms Paper60.Lemma82.plusPoly_120
#print axioms Paper60.Lemma82.powerSeparates_120
