import Paper60.Table1Row33.Assembly
import L82SepGeneric

/-! # `PowerSeparates` at level 72, Δ = ⟨−1, 23, 53⟩ (Worker 2)

X = X_Δ(72), Δ = ⟨−1, 23, 53⟩ (`Table1Row33.L72b.Da` = Table 1 index 33), d = 37
(`Table1Row33.d37`). Frobenius at `p = 37` separates `⟨37⟩`: `37 ∉ Δ`, `⟨37⟩ = ⟨d⟩` (twisted
case), `(T₃₇ − 6)(T₃₇ + 10) = 0` on `⟨37⟩ = 1` (`Table1Row33.T37X_plus`) and `T₃₇ = 0` on
`⟨37⟩ = −1` (`Table1Row33.T37X_minus`). (The index-four level-72 curve Δ = ⟨−1, 47⟩ is a
different application; hence the suffix.) -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Polynomial Paper60.Table1Row33

theorem plusPoly_72_23_53 : plusPoly [6, -10] [] = ((X - 6) * (X + 10) : Polynomial ℤ) := by
  simp only [plusPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [map_neg, C_ofNat]
  ring

theorem powerSeparates_72_23_53 :
    PowerSeparates 72 Paper60.Table1Row33.L72b.Da Paper60.Table1Row33.d37 := by
  refine powerSeparates_of_cusp_tests (p := 37) d37 (by decide) (by decide) (by decide) true rfl
    [6, -10] [] (by decide) (by decide) delta_sq ?_ ?_
  · intro f hf
    rw [plusPoly_72_23_53]
    simp only [map_mul, map_add, map_sub, map_ofNat, aeval_X]
    exact T37X_plus f hf
  · exact T37X_minus

end Paper60.Lemma82

#print axioms Paper60.Lemma82.plusPoly_72_23_53
#print axioms Paper60.Lemma82.powerSeparates_72_23_53
