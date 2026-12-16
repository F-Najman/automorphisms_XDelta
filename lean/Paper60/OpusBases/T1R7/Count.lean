import Paper60.OpusBases.T1R7.Sections
import Paper60.OpusBases.Genus4.Classify

/-! # Table 1, row 7: at most eight automorphisms

The function field of `X_Δ(28)`, `Δ = {±1, ±3, ±9}`, has genus four (`OpusFour.Ramified28.genus_H`).
The canonical coordinates `r = (Y, W, X, Z)/W` of `T1R7.Sections` satisfy the hypotheses of
`Genus4.card_le_cone7`: they lie in `L(D)` with `D = 3·(P₂ + P₁₄) ≥ 0` of degree six, are
independent, nine of their products are independent, `r₀r₂ = r₁²`,
`r₃³ + 5r₁²r₃ = r₁(7r₂² − r₀²)` and `r₁ = 1`. So `#Aut ≤ 8`, the modular count of the row. -/

namespace Paper60.OpusBases.T1R7

open TauCeti TauCeti.RiemannSurface

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L28 = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans OpusFour.Ramified28.genus_H)

theorem finite_field : Finite (L28 ≃ₐ[ℂ] L28) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)

attribute [local instance] finite_field

/-- **At most eight automorphisms of `X_Δ(28)`** (Table 1, row 7). -/
theorem card_aut_le_eight : Nat.card (L28 ≃ₐ[ℂ] L28) ≤ 8 :=
  Genus4.card_le_cone7 MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    genus_field poles_nonneg poles_degree r r_mem r_independent pairs products_r_independent
    r_quad r_cubic ⟨1, 1, by rw [r_one, map_one]⟩

end

end Paper60.OpusBases.T1R7

#print axioms Paper60.OpusBases.T1R7.genus_field
#print axioms Paper60.OpusBases.T1R7.card_aut_le_eight
