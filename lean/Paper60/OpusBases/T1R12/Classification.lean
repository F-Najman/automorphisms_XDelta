import Paper60.OpusBases.T1R12.Sections
import Paper60.OpusBases.T1R12.Bound
import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.AutomorphismTables

/-! # Table 1, row 12: `X_Δ(36)`, `Δ = ⟨−1, 17, 19⟩`, has exactly 36 automorphisms

The `W2` coordinates `rᵢ = zᵢ/z₀` of `T1R12.Sections` (`r₀ = 1`; the `zᵢ` are the seven cusp forms
of `T1R12.Forms`, products of weight-one Eisenstein series with characters, giving the toric
coordinates of the sextic del Pezzo surface through the canonical curve) satisfy the nine binomials
and the curve quadric `C = z₁z₂ + ω z₂z₃ + ω z₃z₄ + z₄z₅ + ω² z₅z₆ + ω² z₆z₁`, and the eighteen
products `pairs` are independent. So `T1R12.card_le` bounds the automorphism group of the function
field by `36`: every automorphism acts on `r` by a matrix that transports the quadrics, hence
preserves the surface (Step 1), normalizes its torus and is monomial with one of the twelve
symmetries of the hexagon (`DP6.classify`), with diagonal part in the order-three torus kernel of
the curve (`T1R12.kernel12`). Thirty-six is the number of modular automorphisms
(`Paper60.table1_modularAutomorphisms 12`), so all automorphisms are modular. -/

namespace Paper60.OpusBases.T1R12

open TauCeti TauCeti.RiemannSurface Paper60.Analytic Paper60.OpusBases.DP6
open Paper60.L21 (ω)
open Paper60.OpusBases.X100 (quadL)

noncomputable section

local instance : CompactSpace Y :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType Y :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem genus_field : TauCeti.genus ℂ L = 7 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := Y)).trans OpusFour.Table1Mask.T1Row12.genus_H)

theorem quadL_mon (a b : Fin 7) (x : Fin 7 → L) :
    quadL ((mon a b).map (Int.cast : ℤ → ℂ)) x = 2 * (x a * x b) := by
  simp only [quadL, mon, Matrix.map_apply, Matrix.of_apply, Int.cast_add,
    apply_ite (Int.cast : ℤ → ℂ), Int.cast_one, Int.cast_zero, add_smul, ite_smul, one_smul,
    zero_smul, Finset.sum_add_distrib, ite_and, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

theorem quadL_B (l : Fin 9) (x : Fin 7 → L) :
    quadL (B l) x =
      2 * (x (binom l).1.1 * x (binom l).1.2) - 2 * (x (binom l).2.1 * x (binom l).2.2) := by
  rw [B_eq, X100.quadL_sub, quadL_mon, quadL_mon]

theorem CAZ_eq : CAZ = mon 1 2 + mon 4 5 - mon 5 6 - mon 6 1 := by decide

theorem CBZ_eq : CBZ = mon 2 3 + mon 3 4 - mon 5 6 - mon 6 1 := by decide

theorem map_cast_add (M N : Matrix (Fin 7) (Fin 7) ℤ) :
    (M + N).map (Int.cast : ℤ → ℂ) = M.map Int.cast + N.map Int.cast :=
  Matrix.map_add _ (fun a b ↦ Int.cast_add a b) M N

theorem map_cast_sub (M N : Matrix (Fin 7) (Fin 7) ℤ) :
    (M - N).map (Int.cast : ℤ → ℂ) = M.map Int.cast - N.map Int.cast :=
  Matrix.map_sub _ (fun a b ↦ Int.cast_sub a b) M N

/-- The value of the curve quadric. -/
theorem quadL_C (x : Fin 7 → L) :
    quadL C x = 2 * (x 1 * x 2 + x 4 * x 5 - x 5 * x 6 - x 6 * x 1) +
      ω • (2 * (x 2 * x 3 + x 3 * x 4 - x 5 * x 6 - x 6 * x 1)) := by
  rw [C, X100.quadL_add, X100.quadL_smul, CAZ_eq, CBZ_eq]
  simp only [map_cast_add, map_cast_sub, X100.quadL_add, X100.quadL_sub, quadL_mon]
  congr 1 <;> [ring; (congr 1; ring)]

/-- The ten quadrics in the form used by `T1R12.card_le`. -/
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
  · rw [show (⟨9, by decide⟩ : Fin 10) = Fin.last 9 from rfl, QC_last, quadL_C,
      Algebra.smul_def]
    have h := r_Q9
    simp only [map_sub, map_neg, map_one] at h
    linear_combination 2 * h

/-- **The function field of `X_Δ(36)` has at most 36 automorphisms.** -/
theorem field_bound : Nat.card (L ≃ₐ[ℂ] L) ≤ 36 :=
  card_le MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed genus_field
    poles_nonneg poles_degree r r_mem r_independent products_r_independent r_quadL r_zero

theorem finite_aut : Finite (Aut H) :=
  Finite.of_injective _ (PlaceStab.autField (X := Y)).injective
attribute [local instance] finite_aut

/-- **|Aut X_Δ(36)| = 36** for `Δ = {1, 17, 19, 35}`. -/
theorem card_aut : Nat.card (Aut H) = 36 := by
  apply le_antisymm
  · exact (Nat.card_le_card_of_injective _ (PlaceStab.autField (X := Y)).injective).trans
      field_bound
  · have hc : Nat.card {u : Aut H // IsModular u} = 36 := Paper60.table1_modularAutomorphisms 12
    rw [← hc]
    exact Finite.card_subtype_le _

theorem all_modular (u : Aut H) : IsModular u := by
  by_contra hu
  have hlt : Nat.card {v : Aut H // IsModular v} < Nat.card (Aut H) :=
    Finite.card_subtype_lt hu
  have hc : Nat.card {u : Aut H // IsModular u} = 36 := Paper60.table1_modularAutomorphisms 12
  rw [hc, card_aut] at hlt
  exact lt_irrefl _ hlt

end

/-- **Table 1, row 12**: `X_Δ(36)` with `Δ = (entries 12).subgroup` has exactly `36`
automorphisms, and all of them are modular. -/
theorem table1_row12_full_aut :
    let r := NormalizerLean.Table1.entries (12 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 36 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) :=
  ⟨card_aut, all_modular⟩

end Paper60.OpusBases.T1R12

#print axioms Paper60.OpusBases.T1R12.field_bound
#print axioms Paper60.OpusBases.T1R12.table1_row12_full_aut
