import Paper60.OpusBases.X60.Sections
import Paper60.OpusBases.X60.Count
import Paper60.OpusBases.After56.Reduce
import Paper60.X0Batch.Genera

/-! # The full analytic automorphism group of X₀(60)

The weight-two sections `rᵢ = yᵢ/e₅` of `X60.Sections` are canonical coordinates on X₀(60) (genus
seven, pole divisor the twelve cusps). They satisfy the ten quadrics, the eighteen products in `pairs`
are independent and `r₁ − r₃ − r₅ = 1`. So `X60.card_le` bounds the automorphism group of the function
field by `2 · 12 = 24`: every automorphism fixes the vertex of the bielliptic cone, permutes the twelve
branch points of `X₀(60) → X₀(60)/w₁₅` by an element of `R` (at most twelve elements), and is
determined by this permutation up to `w₁₅`. The twenty-four modular automorphisms are therefore all
automorphisms (`After56.full60_of_field_lt`).
-/

namespace Paper60.OpusBases.X60

open TauCeti TauCeti.RiemannSurface Paper60.Analytic

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L60 = 7 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus60)

theorem finite_field : Finite (L60 ≃ₐ[ℂ] L60) :=
  finite_algEquiv_of_two_le_genus MeromorphicFunction.isFunctionField
    isIntegrallyClosedIn_of_isAlgClosed (fun _ ↦ Nat.cast_injective.injOn)
      (by rw [genus_field]; decide)
attribute [local instance] finite_field

theorem prs_eq : prs = pairs := by decide

set_option maxHeartbeats 2000000 in
/-- The ten quadrics in the form used by `X60.card_le`. -/
theorem r_quadL : ∀ k, quadL (QC k) r = 0 := by
  intro k
  fin_cases k <;>
    simp only [quadL, QC, QZ, Fin.sum_univ_seven, Matrix.map_apply, Algebra.smul_def] <;>
    simp <;>
    (try simp only [map_ofNat (algebraMap ℂ L60) 2, map_ofNat (algebraMap ℂ L60) 4]) <;>
    [linear_combination 2 * r_Q0; linear_combination 2 * r_Q1; linear_combination 2 * r_Q2;
      linear_combination 2 * r_Q3; linear_combination 2 * r_Q4; linear_combination 2 * r_Q5;
      linear_combination 2 * r_Q6; linear_combination 2 * r_Q7; linear_combination 2 * r_Q8;
      linear_combination 2 * r_Q9]

/-- **The function field of X₀(60) has at most 24 automorphisms.** -/
theorem field_bound : Nat.card (L60 ≃ₐ[ℂ] L60) ≤ 24 :=
  card_le MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_nonneg poles_degree r r_mem r_independent (prs_eq ▸ products_r_independent) r_quadL
    r_norm

/-- **Section 8(a), level 60.** X₀(60) has genus seven and exactly twenty-four analytic
automorphisms, all modular. -/
theorem full60 : X0Batch.Full 60 7 24 :=
  After56.full60_of_field_lt (lt_of_le_of_lt field_bound (by norm_num))

end

end Paper60.OpusBases.X60

#print axioms Paper60.OpusBases.X60.field_bound
#print axioms Paper60.OpusBases.X60.full60
