import Paper60.NextCountsWork.L21Curve
import Paper60.AutomorphismTables

/-! # Table 1, row 0 (zero based): `X_Δ(21)`, `Δ = {±1, ±8}`, has exactly `12` automorphisms,
all modular

* lower bound: `table1_modularAutomorphisms 0` (12 modular automorphisms);
* model: `L21.model21` — the meromorphic function field of the actual compact curve
  `Analytic.Curve (gammaDelta 21 Δ)` contains a nonconstant `x` and `y` with
  `y² = x⁷ + 69x⁴ + 1008x` (weight-one Eisenstein series on `Γ₁(21)`, a weight-fourteen relation
  proved by the Sturm bound on `Γ_Δ(21)`, `L21Model.lean`, `L21Curve.lean`);
* genus three: `L21.k21_genus` (`L21Genus.lean`);
* upper bound: `L21.card_algEquiv_le_twelve_of_model` — a genus-three function field with such
  a model has at most `12` `ℂ`-automorphisms (stabilizer of the branch octic in `PGL₂(ℂ)`,
  `L21Stab.lean`, `L21Upper.lean`).

Since `Aut` is finite and the modular subgroup already has `12` elements, every automorphism is
modular. -/

namespace Paper60

open TauCeti Polynomial

namespace L21

theorem transcendental_of_not_mem_range {x : K21}
    (hx : x ∉ Set.range (algebraMap ℂ K21)) : Transcendental ℂ x := by
  intro halg
  apply hx
  have hint : IsIntegral ℂ x := halg.isIntegral
  have : IsIntegrallyClosedIn ℂ K21 := isIntegrallyClosedIn_of_isAlgClosed
  obtain ⟨c, hc⟩ := IsIntegrallyClosedIn.isIntegral_iff.mp hint
  exact ⟨c, hc⟩

/-- **Upper bound**: `X_Δ(21)` has at most `12` automorphisms. -/
theorem card_aut_le_twelve : Nat.card (Analytic.Aut H) ≤ 12 := by
  obtain ⟨x, y, hx, hy⟩ := model21
  rw [card_aut_eq_card_fieldAut]
  exact card_algEquiv_le_twelve_of_model k21_isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    k21_genus (transcendental_of_not_mem_range hx) hy

end L21

/-- **Table 1, row 0**: `X_Δ(21)` with `Δ = ⟨−1, 13, 8⟩ = {±1, ±8}` has exactly `12`
automorphisms, and all of them are modular. -/
theorem table1_row0_full_aut :
    let r := NormalizerLean.Table1.entries (0 : Fin 42)
    Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 12 ∧
      (∀ u : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular u) := by
  intro r
  have hmod := table1_modularAutomorphisms (0 : Fin 42)
  have h12 : r.modularCount = 12 := by decide
  change Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} =
    r.modularCount at hmod
  rw [h12] at hmod
  have hle : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) ≤ 12 := L21.card_aut_le_twelve
  have : Finite (Analytic.Aut (gammaDelta r.level r.subgroup)) := L21.finiteAut
  have hge : 12 ≤ Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) := by
    rw [← hmod]
    exact Finite.card_subtype_le _
  have heq : Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = 12 := le_antisymm hle hge
  refine ⟨heq, fun u => ?_⟩
  by_contra hu
  have hlt : Nat.card {u : Analytic.Aut (gammaDelta r.level r.subgroup) // Analytic.IsModular u} <
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) :=
    Finite.card_subtype_lt hu
  omega

end Paper60

#print axioms Paper60.L21.card_aut_le_twelve
#print axioms Paper60.table1_row0_full_aut
