import Paper60.NextCountsWork.L24Curve
import Paper60.AutomorphismTables

/-! # Table 1, row 1 (`X_Δ(24)`): reduction of the endpoint to three plane-curve inputs

This is **not** the endpoint `table1_row1_full_aut`: the three hypotheses below are open.  They
are exactly the conclusions of the Tau Ceti theorems on smooth projective plane curves
(`TauCeti.FieldTheory.FunctionField.PlaneCurve.Projective`), applied to the smooth quartic `GP`
(`L24Poly.GP_smooth`) and the model `x = rX/rT`, `y = rS/rT` of `L24Curve.model24`:

* `hgen`: `ℂ⟮x, y⟯ = K24` — genus of the plane quartic (`genus_eq_of_isHomogeneous`, `= 3`),
  genus of `X_Δ(24)` (`= 3`), and the Hurwitz formula, as in `L21Upper.adjoin_eq_top_of_model`;
* `hrank`: `[K24 : ℂ(x)] = 4` — projection from `(0 : 1 : 0)`, which is off the curve
  (`GP(0, 1, 0) = i`);
* `hlin`: the canonical linear system is `L(H) = span{x, y, 1}` for the line section `H`
  (`riemannRochSpace_sub_three_zsmul_sup_poles_eq_span_of_isHomogeneous`), the same holds for
  `σx, σy`, and both line sections are canonical
  (`divisorClass_sub_three_zsmul_sup_poles_eq_canonicalClass_of_isHomogeneous`), so the two
  spaces differ by a factor `h`. -/

namespace Paper60

open MvPolynomial TauCeti
open scoped IntermediateField

namespace L24

noncomputable instance : CompactSpace X24 :=
  H24.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
noncomputable instance : FiniteCWType X24 :=
  H24.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem card_aut_eq_card_fieldAut :
    Nat.card (Analytic.Aut H24) = Nat.card (K24 ≃ₐ[ℂ] K24) :=
  Nat.card_congr (MeromorphicComparison.comapEquiv (X := X24) (Y := X24))

/-- **Conditional upper bound** (inputs `hgen`, `hrank`, `hlin` open). -/
theorem finite_card_aut_le_eight_of_inputs
    (hgen : ℂ⟮rX / rT, rS / rT⟯ = ⊤)
    (hrank : Module.finrank ℂ⟮rX / rT⟯ K24 = 4)
    (hlin : ∀ σ : K24 ≃ₐ[ℂ] K24, ∃ h : K24, h ≠ 0 ∧ ∃ B : Matrix (Fin 3) (Fin 3) ℂ,
      B.det ≠ 0 ∧ ![σ (rX / rT), σ (rS / rT), 1] =
        h • (B.map (algebraMap ℂ K24)).mulVec ![rX / rT, rS / rT, 1]) :
    Finite (Analytic.Aut H24) ∧ Nat.card (Analytic.Aut H24) ≤ 8 := by
  obtain ⟨htr, hG, -, -⟩ := model24
  obtain ⟨hfin, hcard⟩ := card_algEquiv_le_eight_of_linear htr hgen hrank hG hlin
  have := hfin
  refine ⟨Finite.of_injective _
    (MeromorphicComparison.comapEquiv (X := X24) (Y := X24)).injective, ?_⟩
  rw [card_aut_eq_card_fieldAut]
  exact hcard

end L24

/-- **Table 1, row 1, conditional on the three plane-curve inputs**: `X_Δ(24)` has exactly `8`
automorphisms and all of them are modular. -/
theorem table1_row1_full_aut_of_inputs
    (hgen : ℂ⟮L24.rX / L24.rT, L24.rS / L24.rT⟯ = ⊤)
    (hrank : Module.finrank ℂ⟮L24.rX / L24.rT⟯ L24.K24 = 4)
    (hlin : ∀ σ : L24.K24 ≃ₐ[ℂ] L24.K24, ∃ h : L24.K24, h ≠ 0 ∧
      ∃ B : Matrix (Fin 3) (Fin 3) ℂ, B.det ≠ 0 ∧
        ![σ (L24.rX / L24.rT), σ (L24.rS / L24.rT), 1] =
          h • (B.map (algebraMap ℂ L24.K24)).mulVec ![L24.rX / L24.rT, L24.rS / L24.rT, 1]) :
    let r := NormalizerLean.Table1.entries (1 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 8 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod := table1_modularAutomorphisms (1 : Fin 42)
  have h8 : r.modularCount = 8 := by decide
  change Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} =
    r.modularCount at hmod
  rw [h8] at hmod
  obtain ⟨hfin, hle⟩ := L24.finite_card_aut_le_eight_of_inputs hgen hrank hlin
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

#print axioms Paper60.L24.finite_card_aut_le_eight_of_inputs
#print axioms Paper60.table1_row1_full_aut_of_inputs
