import Paper60.OpusBases.T1R9.Sections
import Paper60.OpusBases.T1R9.Count
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismTables

/-! # Table 1, row 9: `X_Δ(31)`, `Δ = ⟨26⟩`, has exactly 10 automorphisms

The `W2` coordinates `rᵢ = xᵢ/x₀` of `T1R9.Sections` (`r₀ = 1`; the `xᵢ` are the echelon basis of
`S₂(Γ_Δ(31))`, built in `T1R9.Coords` from products of a weight-one cusp form `θ₁ − θ₂` of
discriminant `−31` with weight-one forms) satisfy the six quadrics of `T1R9.GeoData`, and the
fifteen products `pairs` are independent. So `T1R9.card_le` bounds the automorphism group of the
function field by `10`:

* every automorphism acts on `r` by a matrix that transports the quadrics (`T1R9.Quad`);
* it preserves the five quadrics of the quintic del Pezzo surface `S ⊃ X_Δ(31)` and acts on the
  skew matrix `Ω` of their linear syzygies by a congruence (`T1R9.Syz`, `T1R9.Skew`);
* the congruence permutes the five decomposable forms of the annihilator of `Ω`
  (`T1R9.Rank2`, `T1R9.Lines`), and the permutation preserves the edges of a pentagon: the lines
  `ℓ_ij` of `S` with the three points where other lines meet them and the residual quadric give
  the invariant `P₂/E₁² = 19/49` on edges and `19/25` on diagonals (`T1R9.Inv`);
* an automorphism is determined by its permutation, and is the identity if the permutation fixes
  an edge pointwise (`T1R9.Count`).

Ten is the number of modular automorphisms (`Paper60.table1_modularAutomorphisms 9`), so all
automorphisms are modular. -/

namespace Paper60.OpusBases.T1R9

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L = 6 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans OpusFour.Table1Mask.T1Row9.genus_H)

theorem finite_field : Finite (L ≃ₐ[ℂ] L) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)
attribute [local instance] finite_field

/-- **The function field of `X_Δ(31)` has at most 10 automorphisms.** -/
theorem field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 10 :=
  card_le MeromorphicFunction.isFunctionField genus_field poles_nonneg poles_degree r r_mem
    r_independent products_r_independent r_quadL r_zero

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X_Δ(31)| = 10** for `Δ = ⟨26⟩ = {1, 5, 6, 25, 26, 30}`. -/
theorem card_aut : Nat.card (Aut H) = 10 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · have hc : Nat.card {u : Aut H // IsModular u} = 10 := Paper60.table1_modularAutomorphisms 9
    rw [← hc]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  have hc : Nat.card {u : Aut H // IsModular u} = 10 := Paper60.table1_modularAutomorphisms 9
  rw [hc, card_aut] at hlt
  exact lt_irrefl _ hlt

end

/-- **Table 1, row 9**: `X_Δ(31)` with `Δ = (entries 9).subgroup` has exactly `10`
automorphisms, and all of them are modular. -/
theorem table1_row9_full_aut :
    let r := NormalizerLean.Table1.entries (9 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 10 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R9

#print axioms Paper60.OpusBases.T1R9.field_bound
#print axioms Paper60.OpusBases.T1R9.table1_row9_full_aut
