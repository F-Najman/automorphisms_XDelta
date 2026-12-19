import Paper60.OpusBases.X34.Sections
import Paper60.OpusBases.X34.Quartic
import Paper60.OpusBases.After56.Reduce
import Paper60.X0Batch.Genera

/-! # The full analytic automorphism group of X₀(34)

The canonical coordinates `r` of `X34.Sections` (`r₀ = 1`) embed X₀(34) as the plane quartic
`F = −x⁴ − 6x²y² + 8y⁴ − 8x²z² + 6y²z² + z⁴ = 0`. Every automorphism acts on `r` projectively by a
matrix preserving the quartic up to a scalar (`X34.preserves_of_act`). The involutive homologies
preserving `F` are the three sign changes, with centres the coordinate vectors
(`X34.centre_of_polar`), so such a matrix permutes the coordinate axes; the coefficients of `F`
allow only the trivial permutation, and the matrix is `diag(a, ±a, ±a)`
(`X34.diag_of_preserves`): the automorphism maps `r₁` to `±r₁` and `r₂` to `±r₂`. Since
`ℂ(r₁, r₂)` is the whole function field, it has at most four automorphisms (`X34.card_le`), fewer
than twice the four modular automorphisms (`After56.full34_of_field_lt`). -/

namespace Paper60.OpusBases.X34

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L34 = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus34)

/-- The fourteen quartic monomials other than `r₂⁴` are independent. -/
theorem quartics_r_independent : LinearIndependent ℂ (quartics r) := by
  convert quartic_r_independent using 1
  funext a
  fin_cases a <;> simp [quartics, quarticMonomial, quartExp]

/-- The function field of X₀(34) has at most 4 automorphisms. -/
theorem field_bound : Nat.card (L34 ≃ₐ[ℂ] L34) ≤ 4 :=
  card_le MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_nonneg poles_degree r r_mem r_independent pairs products_r_independent
    quartics_r_independent r_quartic r_zero

/-- **Section 8(a), level 34.** X₀(34) has genus three and exactly four analytic automorphisms,
all modular. -/
theorem full34 : X0Batch.Full 34 3 4 :=
  After56.full34_of_field_lt (lt_of_le_of_lt field_bound (by norm_num))

end

end Paper60.OpusBases.X34

#print axioms Paper60.OpusBases.X34.field_bound
#print axioms Paper60.OpusBases.X34.full34
