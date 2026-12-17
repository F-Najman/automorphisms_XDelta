import Paper60.OpusBases.X45.Sections
import Paper60.OpusBases.X45.Quartic
import Paper60.OpusBases.After56.Reduce
import Paper60.X0Batch.Genera

/-! # The full analytic automorphism group of X₀(45)

The canonical coordinates `r` of `X45.Sections` embed X₀(45) as the plane quartic
`x⁴ − 21x²y² + 9y⁴ + 7x²z² + 3y²z² + z⁴ = 0`. Every automorphism acts on `r` projectively by a
matrix preserving the quartic up to a scalar (`X45.preserves_of_act`), the third column of the
inverse matrix is one of nine centres (`X45.exists_centre`), and the matrices with a given centre
differ by sign changes of the coordinates (`X45.diag_of_same_centre`). So the function field has at
most `9 · 4 = 36 < 48` automorphisms (`X45.card_le`), and the `24` modular automorphisms are all
automorphisms (`After56.full45_of_field_lt`). -/

namespace Paper60.OpusBases.X45

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L45 = 3 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus45)

/-- The fourteen quartic monomials other than `r₂⁴` are independent. -/
theorem quartics_r_independent : LinearIndependent ℂ (quartics r) := by
  convert quartic_r_independent using 1
  funext a
  fin_cases a <;> simp [quartics, quarticMonomial, quartExp]

/-- The plane quartic equation of X₀(45). -/
theorem r_Fq : Fq (r 0) (r 1) (r 2) = 0 := by
  simp only [Fq]
  exact r_quartic

/-- The function field of X₀(45) has at most 36 automorphisms. -/
theorem field_bound : Nat.card (L45 ≃ₐ[ℂ] L45) ≤ 36 :=
  card_le MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_nonneg poles_degree r r_mem r_independent pairs products_r_independent
    quartics_r_independent r_Fq r0_add_r2

/-- **Level 45.** The automorphism group of X₀(45) is the modular group of order 24. -/
theorem full45 : X0Batch.Full 45 3 24 :=
  After56.full45_of_field_lt (lt_of_le_of_lt field_bound (by norm_num))

end

end Paper60.OpusBases.X45

#print axioms Paper60.OpusBases.X45.field_bound
#print axioms Paper60.OpusBases.X45.full45
