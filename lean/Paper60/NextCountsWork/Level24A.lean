import Paper60.NextCountsWork.Level24

/-! # Table 1, row 1: `X_Δ(24)`, `Δ = ⟨−1, 17, 7⟩`, has exactly 8 automorphisms, all modular

Lower bound: `table1_modularAutomorphisms 1`. Upper bound: the canonical model is the smooth plane
quartic `GP = 4X⁴ − 4X²st + i(s⁴ − t⁴)` on the actual curve (`L24Curve.model24`), every
automorphism is linear on it (`Level24.hlin24`), and the projective stabilizer has at most 8
elements (`L24Stab.stab_classify`, `L24Lin.card_algEquiv_le_eight_of_linear`). -/

namespace Paper60

/-- **Table 1, row 1**: `X_Δ(24)` with `Δ = (entries 1).subgroup` has exactly `8` automorphisms,
and all of them are modular. -/
theorem table1_row1_full_aut :
    let r := NormalizerLean.Table1.entries (1 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  table1_row1_full_aut_of_inputs L24.hgen24 L24.hrank24 L24.hlin24

end Paper60

#print axioms Paper60.table1_row1_full_aut
