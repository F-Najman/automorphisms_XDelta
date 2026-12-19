import Paper60.OpusBases.X43.Sections
import Paper60.OpusBases.X43.Quartic
import Paper60.OpusBases.After56.Reduce
import Paper60.X0Batch.Genera

/-! # The full analytic automorphism group of X₀(43)

The canonical coordinates `r` of `X43.Sections` (`r₀ = 1`) embed X₀(43) as the plane quartic
`F = z⁴ + z²·q₂(x, y) + q₄(x, y) = 0`. Every automorphism acts on `r` projectively by a matrix
preserving the quartic up to a scalar (`X43.preserves_of_act`). The only involutive homology
preserving `F` is `diag(1, 1, −1)` (`X43.centre_of_polar`), so such a matrix is `diag(a, a, ±a)`
(`X43.diag_of_preserves`): the automorphism fixes `r₁` and maps `r₂` to `±r₂`. Since
`ℂ(r₁, r₂)` is the whole function field, it has at most two automorphisms (`X43.card_le`), fewer
than twice the two modular automorphisms (`After56.full43_of_field_lt`). -/

namespace Paper60.OpusBases.X43

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L43 = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus43)

/-- The fourteen quartic monomials other than `r₂⁴` are independent. -/
theorem quartics_r_independent : LinearIndependent ℂ (quartics r) := by
  convert quartic_r_independent using 1
  funext a
  fin_cases a <;> simp [quartics, quarticMonomial, quartExp]

/-- The function field of X₀(43) has at most 2 automorphisms. -/
theorem field_bound : Nat.card (L43 ≃ₐ[ℂ] L43) ≤ 2 :=
  card_le MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_nonneg poles_degree r r_mem r_independent pairs products_r_independent
    quartics_r_independent r_quartic r_zero

/-- **Section 8(a), level 43.** X₀(43) has genus three and exactly two analytic automorphisms,
all modular. -/
theorem full43 : X0Batch.Full 43 3 2 :=
  After56.full43_of_field_lt (lt_of_le_of_lt field_bound (by norm_num))

end

end Paper60.OpusBases.X43

#print axioms Paper60.OpusBases.X43.field_bound
#print axioms Paper60.OpusBases.X43.full43
