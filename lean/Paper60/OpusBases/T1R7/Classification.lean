import Paper60.OpusBases.T1R7.Count
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismTables

/-! # Table 1, row 7: `X_Δ(28)`, `Δ = ⟨−1, 19⟩`, has exactly 8 automorphisms

`T1R7.card_aut_le_eight` bounds the function-field automorphism group by 8 (the cone model
`y³ + 5t²y = t(7t⁴ − 1)`, `Genus4.card_le_cone7`); the eight modular automorphisms of Table 1
realize the bound. -/

namespace Paper60.OpusBases.T1R7

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] finite_field

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

theorem modular_card : Nat.card {u : Aut H // IsModular u} = 8 :=
  Paper60.table1_modularAutomorphisms 7

/-- **|Aut X_Δ(28)| = 8** for `Δ = ⟨−1, 19⟩`. -/
theorem card_aut : Nat.card (Aut H) = 8 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      card_aut_le_eight
  · rw [← modular_card]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  rw [modular_card, card_aut] at hlt
  exact lt_irrefl _ hlt

end

/-- **Table 1, row 7**: `X_Δ(28)` with `Δ = (entries 7).subgroup` has exactly `8` automorphisms,
and all of them are modular. -/
theorem table1_row7_full_aut :
    let r := NormalizerLean.Table1.entries (7 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R7

#print axioms Paper60.OpusBases.T1R7.table1_row7_full_aut
