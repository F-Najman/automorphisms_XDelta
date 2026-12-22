import CheckTable1Row32
import L82SepGeneric

/-! # `PowerSeparates` at level 69 (Worker 2)

X = X_Δ(69), Δ = ⟨−1, 44⟩ (`X0Batch.Cover69.Da`), d = 2 (`OpusFour.Row32.d2`). A Frobenius at
`p = 11` separates `⟨2⟩` on `ℚ₂ ⊗ T₂(J_Δ(69))`: `11 ∈ Δ` (no twist), `T₁₁` is annihilated by
`(X − 4)(X² + 6X + 4)` where `⟨2⟩ = 1` and vanishes where `⟨2⟩ = −1`
(`OpusFour.table1_row32_hecke_tests`, i.e. `OpusBases.T1R32.cusp_tests`). -/

set_option autoImplicit false
set_option maxHeartbeats 1800000

namespace Paper60.Lemma82

open Polynomial

theorem powerSeparates_69 :
    PowerSeparates 69 Paper60.X0Batch.Cover69.Da Paper60.OpusFour.Row32.d2 := by
  have ht := Paper60.OpusFour.table1_row32_hecke_tests
  refine powerSeparates_of_cusp_tests (p := 11) Paper60.OpusFour.Row32.d2 (by decide) (by decide)
    (by decide) false (Paper60.X0Batch.Cover69.mem_Da_iff.mpr (by decide +kernel)) [4] [(6, 4)]
    (by decide) (by decide)
    (Paper60.OggPort.DiamondCompare.diamond_square 69 _ _
      (Paper60.X0Batch.Cover69.mem_Da_iff.mpr (by decide +kernel))) ?_ ?_
  · intro f hf
    have e : plusPoly [4] [(6, 4)] = (X - 4) * (X ^ 2 + 6 * X + 4) := by
      simp only [plusPoly, List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      rfl
    rw [e]
    exact ht.1 f hf
  · intro f hf
    simpa using ht.2 f hf

end Paper60.Lemma82

#print axioms Paper60.Lemma82.powerSeparates_69
