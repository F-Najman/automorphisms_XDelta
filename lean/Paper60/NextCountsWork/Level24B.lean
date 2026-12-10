import Paper60.NextCountsWork.L24BCurve
import Paper60.NextCountsWork.L24Genus
import Paper60.NextCountsWork.QuarticGlue
import Paper60.AutomorphismTables

/-! # Table 1, row 2: `X_Δ(24)`, `Δ = ⟨−1, 23, 5⟩ = {±1, ±5}`, has exactly 8 automorphisms, all
modular

Lower bound: `table1_modularAutomorphisms 2` (eight modular automorphisms).

Upper bound, on the actual curve `X24 = Analytic.Curve (gammaDelta 24 Δ)`:
* `L24BEta`, `L24BJets`, `L24BRel`: the eta quotients `f₀, h₁, h₂ ∈ S₂(Γ_Δ(24))`, their exact
  `q`-expansions to `q⁶⁴`, and the weight-eight relation `RB(f₀, h₁, h₂) = 0` (Sturm bound 65);
* `L24BCurve.model24`: with `r² = 3`, `μ⁴ = 2 + r`, the functions `x = rX/rT`, `y = rS/rT`
  satisfy the smooth quartic `G₂(x, y, 1) = 0`, `G₂ = 12X⁴ − 12X²st + 4s²t² − s⁴ − t⁴`, and `x`
  is transcendental;
* `hgen24`, `hrank24`, `hlin24` (below): `ℂ⟮x, y⟯ = K24` (plane genus 3, `g(X_Δ(24)) ≤ 4`,
  Hurwitz), `[K24 : ℂ(x)] = 4` (projection from `(0:1:0)`, `G₂(0,1,0) = −1`), and every
  automorphism acts linearly on `(x : y : 1)` (canonical line sections);
* `L24BStab.stab_classify` + `L24BLin.card_algEquiv_le_eight_of_linear`: the projective stabilizer
  of `G₂` has eight elements, so `#Aut_ℂ(K24) ≤ 8`. -/

namespace Paper60

open MvPolynomial TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped IntermediateField

namespace L24B

noncomputable instance : CompactSpace X24 :=
  H24.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X24 :=
  H24.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H24) = Nat.card (K24 ≃ₐ[ℂ] K24) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X24) (Y := X24))

theorem k24_genus_lt : TauCeti.genus ℂ K24 < 5 :=
  L24Genus.genus_K_lt_five D24 L24Genus.row2_index L24Genus.row2_neg_one

theorem k24_isFunctionField : IsFunctionField ℂ K24 := MeromorphicFunction.isFunctionField

theorem k24_isIntegrallyClosedIn : IsIntegrallyClosedIn ℂ K24 :=
  isIntegrallyClosedIn_of_isAlgClosed

theorem hgen24 : ℂ⟮rX / rT, rS / rT⟯ = ⊤ :=
  QuarticGlue.adjoin_eq_top_of_smoothQuartic k24_isFunctionField
    k24_isIntegrallyClosedIn k24_genus_lt G2P_isHomogeneous G2P_smooth model24.1
    model24.2.1

theorem hrank24 : Module.finrank ℂ⟮rX / rT⟯ K24 = 4 := by
  have h := finrank_adjoin_sub_mul_eq_of_isHomogeneous (K := ℂ) G2P_isHomogeneous G2P_smooth
    model24.1 hgen24 model24.2.1 (c := 0) (by simp [G2P])
  rw [map_zero, zero_mul, sub_zero] at h
  exact h

theorem hlin24 (σ : K24 ≃ₐ[ℂ] K24) : ∃ h : K24, h ≠ 0 ∧
    ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.det ≠ 0 ∧
      ![σ (rX / rT), σ (rS / rT), 1] = h • (B.map (algebraMap ℂ K24)).mulVec ![rX / rT, rS / rT, 1] :=
  QuarticGlue.exists_linear_of_smoothQuartic k24_isFunctionField
    k24_isIntegrallyClosedIn G2P_isHomogeneous G2P_smooth model24.1 model24.2.2.2 hgen24
    model24.2.1 σ

/-- **Upper bound**: `X_Δ(24)` (row 2) has finitely many, at most `8`, automorphisms. -/
theorem finite_card_aut_le_eight :
    Finite (Analytic.Aut H24) ∧ Nat.card (Analytic.Aut H24) ≤ 8 := by
  obtain ⟨htr, hG, -, -⟩ := model24
  obtain ⟨hfin, hcard⟩ := card_algEquiv_le_eight_of_linear htr hgen24 hrank24 hG hlin24
  have := hfin
  refine ⟨Finite.of_injective _
    (MeromorphicComparison.comapEquiv (X := X24) (Y := X24)).injective, ?_⟩
  rw [card_aut_eq_card_fieldAut]
  exact hcard

end L24B

/-- **Table 1, row 2**: `X_Δ(24)` with `Δ = (entries 2).subgroup = {±1, ±5}` has exactly `8`
automorphisms, and all of them are modular. -/
theorem table1_row2_full_aut :
    let r := NormalizerLean.Table1.entries (2 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod := table1_modularAutomorphisms (2 : Fin 42)
  have h8 : r.modularCount = 8 := by decide
  change Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} =
    r.modularCount at hmod
  rw [h8] at hmod
  obtain ⟨hfin, hle⟩ := L24B.finite_card_aut_le_eight
  have hle' : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ≤ 8 := hle
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := hfin
  have hge : 8 ≤ Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) := by
    rw [← hmod]
    exact Finite.card_subtype_le _
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 := le_antisymm hle' hge
  refine ⟨heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L24B.hgen24
#print axioms Paper60.L24B.hrank24
#print axioms Paper60.L24B.hlin24
#print axioms Paper60.L24B.finite_card_aut_le_eight
#print axioms Paper60.table1_row2_full_aut
