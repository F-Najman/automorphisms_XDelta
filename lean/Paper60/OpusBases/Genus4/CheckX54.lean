import Paper60.OpusBases.Genus4.Classify
import Paper60.OpusBases.X54.Classification

/-! # Check: the generic bicyclic bound recovers X₀(54)

`card_le_bicyclic` with `α = 8`, `β = 1`, `γ = −1`, `ρ = −1` and the data of `X54` gives
`#Aut ≤ 36` again; this tests that the generic hypotheses are the ones a new level supplies. -/

namespace Paper60.OpusBases.Genus4

open TauCeti TauCeti.RiemannSurface Paper60.OpusBases.X54

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

attribute [local instance] X54.finite_field

local instance : Fact (Nat.Prime 19) := ⟨by norm_num⟩

theorem x54_via_generic : Nat.card (L54 ≃ₐ[ℂ] L54) ≤ 36 := by
  have := card_le_bicyclic (α := 8) (β := 1) (γ := -1) (ρ := -1)
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_nonneg poles_degree r r_mem r_independent pairs products_r_independent
    one_ne_zero (by norm_num) (by norm_num) (by norm_num)
    (by have h := r_quad; linear_combination h)
    (by have h := r_cubic; simp only [map_ofNat, map_one, map_neg, map_mul]; linear_combination h)
    ⟨1, 1, by rw [r_one, map_one]⟩
    branchZ 19 branchZ_monic 2 3 8 [12, 14, 18] branch_nodup (by rw [branchZ_natDegree]; rfl)
    branchZ_roots (fun z ↦ by rw [branch_root_iff])
  rw [stab] at this
  simpa using this

end Paper60.OpusBases.Genus4

#print axioms Paper60.OpusBases.Genus4.x54_via_generic
