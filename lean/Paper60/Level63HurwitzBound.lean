import Paper60.Level63FiniteAutomorphisms
import TauCeti.FieldTheory.FunctionField.Automorphism.HurwitzBound

/-! The characteristic-zero Hurwitz bound for the actual level-63 curve. -/

namespace Paper60.Level63

open TauCeti TauCeti.RiemannSurface
open scoped Manifold

local instance compactSpaceHurwitz : CompactSpace CoverCurve :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Every biholomorphism of the compact level-63 curve acts on its genus-nine
meromorphic function field, so the full automorphism group has order at most 672. -/
theorem card_coverAut_le_672 : Nat.card CoverAut ≤ 672 := by
  let e := MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := Finite.of_injective _ e.symm.injective
  rw [Nat.card_congr e]
  have h := card_algEquiv_le_eighty_four_mul_genus_sub_one_of_charZero
    (F := CoverField) MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (by rw [coverField_genus]; decide)
  simpa only [coverField_genus] using h

end Paper60.Level63
