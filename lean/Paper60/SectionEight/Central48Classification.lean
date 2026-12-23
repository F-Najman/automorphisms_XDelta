import Paper60.SectionEight.Central48Pair
import Paper60.SectionEight.Central48QuarticGenus
import Paper60.SectionEight.CentralIsomorphism

/-! # The automorphism group of the compact analytic X₁(24)

The two unramified double covers have nonisomorphic genus-three quotients.
Their deck involutions and the Atkin–Lehner witnesses exclude order 48.
-/

namespace Paper60.SectionEight.Central48

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Paper60.Analytic Central48Pair Central48Covers
open NormalizerLean (pmOne)

noncomputable section

local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType X :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

private theorem genus_field : TauCeti.genus ℂ (MeromorphicFunction X) = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := X)).trans genus_x1_24)

/-- The compact complex curve X₁(24) has exactly sixteen automorphisms,
and all of them are modular. -/
theorem classification_24 :
    Nat.card (Aut (gammaDelta 24 (pmOne 24))) = 16 ∧
      ∀ u : Aut (gammaDelta 24 (pmOne 24)), IsModular u := by
  obtain ⟨d, e, hd, he, hdf, hef, hdm, hem, hne⟩ :=
    Central48Pair.pair pmOne_le_delta24 pmOne_le_seven cover_24 cover_seven
      table1_row2_full_aut.2 table1_row1_full_aut.2 CentralQuartics.not_isomorphic
  exact Central48Pair.classification genus_field d e hd he hdf hef hdm hem hne

theorem card_aut_ne_48 : Nat.card (Aut (gammaDelta 24 (pmOne 24))) ≠ 48 := by
  rw [classification_24.1]
  decide

end
end Paper60.SectionEight.Central48
