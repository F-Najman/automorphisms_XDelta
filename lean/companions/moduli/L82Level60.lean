import Paper60.OpusFour.Row29.Assembly
import L82SepGeneric

/-! # `PowerSeparates` at level 60 (Worker 2)

X = X_Δ(60), Δ = ⟨−1, 43, 11⟩ (`X0Batch.Ramified60.Da` = Table 1 index 29), d = 13
(`OpusFour.Row29.d13`). Frobenius at `p = 13` separates `⟨13⟩`: here `13 ∉ Δ`, `⟨13⟩ = ⟨d⟩`
(twisted case), `T₁₃² = 4` on `⟨13⟩ = 1` (`Row29.T13X_plus`) and `T₁₃ = 0` on `⟨13⟩ = −1`
(`Row29.T13X_minus`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Polynomial Paper60.OpusFour.Row29

theorem plusPoly_60 : plusPoly [2, -2] [] = (X ^ 2 - 4 : Polynomial ℤ) := by
  simp only [plusPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [map_neg, C_ofNat]
  ring

theorem powerSeparates_60 :
    PowerSeparates 60 Paper60.X0Batch.Ramified60.Da Paper60.OpusFour.Row29.d13 := by
  refine powerSeparates_of_cusp_tests (p := 13) d13 (by decide) (by decide) (by decide) true rfl
    [2, -2] [] (by decide) (by decide) delta_sq ?_ ?_
  · intro f hf
    rw [plusPoly_60]
    simp only [map_sub, map_pow, map_ofNat, aeval_X]
    rw [LinearMap.sub_apply, pow_two, mul_apply_eq_comp]
    change T13X (T13X f) - (4 : Module.End ℂ SX) f = 0
    rw [T13X_plus f hf]
    change (4 : ℂ) • f - ((4 : ℕ) : Module.End ℂ SX) f = 0
    rw [natCast_apply_eq_smul, ← Nat.cast_smul_eq_nsmul ℂ, Nat.cast_ofNat, sub_self]
  · exact T13X_minus

end Paper60.Lemma82

#print axioms Paper60.Lemma82.plusPoly_60
#print axioms Paper60.Lemma82.powerSeparates_60
