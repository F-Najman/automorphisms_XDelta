import Paper60.OpusBases.X80.Sections
import Paper60.OpusBases.X80.Bound
import Paper60.OpusBases.After56.Reduce
import Paper60.X0Batch.Genera
import Paper60.X0Batch.Modular

/-! # The full analytic automorphism group of X₀(80)

The `W2` coordinates `rᵢ = zᵢ/z₀` of `X80.Sections` (`r₀ = 1`; the `zᵢ` are the seven eta
quotients giving the toric coordinates of the sextic del Pezzo surface through the canonical curve,
`z₀ = η₄²η₂₀²`) satisfy the nine binomials and the diagonal curve quadric `C`, and the eighteen
products `pairs` are independent. So `X80.card_le` bounds the automorphism group of the function
field by `48`: every automorphism acts on `r` by a matrix that transports the quadrics, hence
preserves the surface (Step 1), normalizes its torus and is monomial with one of the twelve
symmetries of the hexagon (`DP6.classify`), with diagonal part one of the four torus elements
`(±1, ±1)` relative to a fixed automorphism with the same symmetry (`X80.kernel80`). Forty-eight is
fewer than twice the forty-eight modular automorphisms, so all automorphisms are modular
(`After56.full_of_field_le`). -/

namespace Paper60.OpusBases.X80

open TauCeti TauCeti.RiemannSurface Paper60.Analytic Paper60.OpusBases.DP6

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L80 = 7 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans X0Batch.genus80)

theorem quadL_mon (a b : Fin 7) (x : Fin 7 → L80) :
    quadL ((mon a b).map (Int.cast : ℤ → ℂ)) x = 2 * (x a * x b) := by
  simp only [quadL, mon, Matrix.map_apply, Matrix.of_apply, Int.cast_add, apply_ite (Int.cast : ℤ → ℂ),
    Int.cast_one, Int.cast_zero, add_smul, ite_smul, one_smul, zero_smul, Finset.sum_add_distrib,
    ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ,
    ite_true]
  ring

theorem quadL_B (l : Fin 9) (x : Fin 7 → L80) :
    quadL (B l) x =
      2 * (x (binom l).1.1 * x (binom l).1.2) - 2 * (x (binom l).2.1 * x (binom l).2.2) := by
  rw [B_eq, quadL_sub, quadL_mon, quadL_mon]

/-- The ten quadrics in the form used by `X80.card_le`. -/
theorem r_quadL : ∀ k, quadL (QC k) r = 0 := by
  intro k
  fin_cases k
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q0
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q1
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q2
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q3
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q4
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q5
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q6
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q7
  · rw [QC_lt _ (by decide), quadL_B]; simp [binom]; linear_combination 2 * r_Q8
  · rw [show (⟨9, by decide⟩ : Fin 10) = Fin.last 9 from rfl, QC_last]
    simp only [quadL, C, CZ, Fin.sum_univ_seven, Matrix.map_apply, Algebra.smul_def]
    simp
    simp only [map_ofNat (algebraMap ℂ L80) 2, map_ofNat (algebraMap ℂ L80) 4]
    linear_combination 2 * r_Q9

/-- **The function field of X₀(80) has at most 48 automorphisms.** -/
theorem field_bound : Nat.card (L80 ≃ₐ[ℂ] L80) ≤ 48 :=
  card_le MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_nonneg poles_degree r r_mem r_independent products_r_independent r_quadL r_zero

/-- **Section 8(a), level 80.** X₀(80) has genus seven and exactly forty-eight analytic
automorphisms, all modular. -/
theorem full80 : X0Batch.Full 80 7 48 :=
  After56.full_of_field_le X0Batch.genus80 (by decide) X0Batch.modular80 field_bound (by decide)

end

end Paper60.OpusBases.X80

#print axioms Paper60.OpusBases.X80.field_bound
#print axioms Paper60.OpusBases.X80.full80
