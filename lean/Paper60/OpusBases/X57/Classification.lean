import Paper60.OpusBases.X57.Sections
import Paper60.OpusBases.X57.Bound
import Paper60.OpusBases.After56.Reduce
import Paper60.X0Batch.Genera

/-! # The full analytic automorphism group of X₀(57)

The canonical coordinates `r` of `X57.Sections` (`r₀ = 1`) embed X₀(57) in `ℙ⁴` as the base locus
of the net of quadrics of `X57.Net`. Every automorphism acts on `r` by a matrix up to a factor,
and the matrix preserves the net; such a matrix is a multiple of one of four diagonal sign
matrices (`X57.classify`), and proportional matrices come from the same automorphism
(`X57.faithful`). So the function field has at most four automorphisms (`X57.card_le`), fewer
than twice the four modular automorphisms (`After56.full57_of_field_lt`). -/

namespace Paper60.OpusBases.X57

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L57 = 5 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus57)

/-- The function field of X₀(57) has at most 4 automorphisms. -/
theorem field_bound : Nat.card (L57 ≃ₐ[ℂ] L57) ≤ 4 :=
  card_le MeromorphicFunction.isFunctionField genus_field poles_nonneg poles_degree r r_mem
    r_independent products_r_independent r_quadrics r_zero

/-- **Section 8(a), level 57.** X₀(57) has genus five and exactly four analytic automorphisms,
all modular. -/
theorem full57 : X0Batch.Full 57 5 4 :=
  After56.full57_of_field_lt (lt_of_le_of_lt field_bound (by norm_num))

end

end Paper60.OpusBases.X57

#print axioms Paper60.OpusBases.X57.field_bound
#print axioms Paper60.OpusBases.X57.full57
