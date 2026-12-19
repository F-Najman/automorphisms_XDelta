import Paper60.OpusBases.X98.Sections
import Paper60.OpusBases.X98.Count
import Paper60.OpusBases.After56.Reduce
import Paper60.X0Batch.Genera

/-! # The full analytic automorphism group of X₀(98)

The canonical coordinates `r` of `X98.Sections` (`r₆ = 1`) embed X₀(98) in `ℙ⁶` on the ten quadrics
of `X98.QData`. Every automorphism of the function field acts on `r` by a matrix up to a factor,
and the matrix transports the quadrics (`X98.Quad`). Such a matrix

* preserves the nine quadrics of the singular sextic del Pezzo surface `S ⊃ X₀(98)` (linear
  syzygies, `X98.Syz`),
* hence normalizes their Lie algebra and its nilradical `n`, and preserves the flag
  `ker n = ⟨e₀⟩ ⊂ ker n² = F₃ ⊂ ker n³ = F₅` (`X98.Lie`),
* permutes the four points `P_j` of the curve on the plane `F₃` (`X98.Points`), and if it fixes
  `P₀` it is a scalar (`X98.Stab`: a transposition of `P₂, P₃` is excluded by `X98.Swap`, the
  identity on `F₃` forces the identity by `X98.Kern`).

So the function field has at most four automorphisms (`X98.card_le`, `field_bound`), fewer than
twice the four modular automorphisms (`After56.full_of_field_le`). -/

namespace Paper60.OpusBases.X98

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L98 = 7 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus98)

/-- **The function field of X₀(98) has at most 4 automorphisms.** -/
theorem field_bound : Nat.card (L98 ≃ₐ[ℂ] L98) ≤ 4 :=
  card_le MeromorphicFunction.isFunctionField genus_field poles_nonneg poles_degree r r_mem
    r_independent products_r_independent r_quad r_six

/-- **Section 8(a), level 98.** X₀(98) has genus seven and exactly four analytic automorphisms,
all modular. -/
theorem full98 : X0Batch.Full 98 7 4 :=
  After56.full_of_field_le X0Batch.genus98 (by decide) X0Batch.modular98 field_bound (by decide)

end

end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.field_bound
#print axioms Paper60.OpusBases.X98.full98
