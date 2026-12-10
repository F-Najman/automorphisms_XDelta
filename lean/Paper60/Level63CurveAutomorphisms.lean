import Paper60.Level63CoordinateField
import Paper60.Level63DistinctCurveAutomorphisms
import Paper60.Level63RatioCone
import Paper60.Level63FiniteAutomorphisms

/-! The 96 projective words act distinctly on the compact analytic modular curve. -/

namespace Paper60.Level63

open CanonicalQExpansion MvPolynomial
open scoped MatrixGroups

/-- Each of the 96 words acts on the actual curve with the prescribed pullback
on the generating coordinate ratios. The pivot may be any of the nine coordinates. -/
theorem exists_distinctCurveAutomorphisms (s : Fin 9) :
    ∃ e : Fin 96 ↪ CoverAut, ∀ i (p : MvPolynomial (Fin 9) ℂ),
      MeromorphicComparison.comapEquiv (e i) (aeval (projectiveRatios ratioCoord s) p) =
        aeval (projectiveRatios (wordVector i ratioCoord) s) p :=
  exists_distinctCurveAutomorphisms_of_coordinates ratioCoord s ratio_independent
    (projectiveField_eq_top s) ratioCoord_onCone 63 growth_lower

/-- At least 96 distinct biholomorphisms of the compactified quotient at the
exceptional intermediate subgroup of level 63. -/
noncomputable def distinctCurveAutomorphisms : Fin 96 ↪ CoverAut :=
  (exists_distinctCurveAutomorphisms 0).choose

/-- The full group and its nonmodular subset have at least 96 and 48
members respectively. -/
theorem curveAutomorphism_lower_bounds :
    96 ≤ Nat.card CoverAut ∧ 48 ≤ Nat.card {u : CoverAut // ¬ Analytic.IsModular u} :=
  card_cover_and_nonmodular_lower distinctCurveAutomorphisms

/-- The exceptional intermediate subgroup at level 63 realizes the existence
direction in the analytic classification of Theorem 1.1. -/
theorem exists_nonmodular_curveAutomorphism : ∃ u : CoverAut, ¬ Analytic.IsModular u := by
  have hp : 0 < Nat.card {u : CoverAut // ¬ Analytic.IsModular u} :=
    lt_of_lt_of_le (by decide : 0 < 48) curveAutomorphism_lower_bounds.2
  obtain ⟨u⟩ := (Nat.card_pos_iff.mp hp).1
  exact ⟨u.val, u.property⟩

/-- With the lower bound proved on the actual curve, the upper bound is the
remaining numerical assertion at level 63 in the analytic Theorem 1.1. -/
theorem level63Conclusion_iff_upper_bound :
    Level63Conclusion ↔ Nat.card CoverAut ≤ 96 := by
  rw [level63Conclusion_iff]
  exact ⟨fun h ↦ h.le, fun h ↦ Nat.le_antisymm h curveAutomorphism_lower_bounds.1⟩

end Paper60.Level63
