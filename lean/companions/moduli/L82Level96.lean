import Paper60.Row96Hecke.Assembly
import L82SepGeneric

/-! # `PowerSeparates` at level 96 (Worker 2)

X = X_Δ(96), Δ = ⟨−1, 43, 95⟩ (`Row96Hecke.Da` = `NearHurwitzWork.L96.D96` = Table 1 index 37),
d = 7 (`Row96Hecke.d7`). Frobenius at `p = 5` separates `⟨7⟩`: `5 ∈ Δ` (no twist),
`T₅² = 4` on `⟨7⟩ = 1` (`Row96Hecke.T5X_sq_sub_four`) and `T₅ = 0` on `⟨7⟩ = −1`
(`Row96Hecke.T5X_minus`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Polynomial Paper60.Row96Hecke

theorem plusPoly_96 : plusPoly [2, -2] [] = (X ^ 2 - 4 : Polynomial ℤ) := by
  simp only [plusPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
  simp only [map_neg, C_ofNat]
  ring

theorem powerSeparates_96 :
    PowerSeparates 96 Paper60.Row96Hecke.Da Paper60.Row96Hecke.d7 := by
  refine powerSeparates_of_cusp_tests (p := 5) d7 (by decide) (by decide) (by decide) false
    seven_not_mem_Da_five_mem_Da.2 [2, -2] [] (by decide) (by decide)
    (Paper60.OggPort.DiamondCompare.diamond_square 96 Da d7
      (NearHurwitzWork.L96.mem_D96_iff.mpr (by decide +kernel))) ?_ ?_
  · intro f hf
    rw [plusPoly_96]
    simp only [map_sub, map_pow, map_ofNat, aeval_X]
    exact T5X_sq_sub_four f hf
  · exact T5X_minus

end Paper60.Lemma82

#print axioms Paper60.Lemma82.plusPoly_96
#print axioms Paper60.Lemma82.powerSeparates_96
