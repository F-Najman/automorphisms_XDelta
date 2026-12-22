import MarkedTheorem11
import Paper60Criterion

/-! Agreement between the criterion and the marked classification. -/

set_option autoImplicit false
namespace Paper60.MarkedCurve

open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionSeven Paper60.OggPort
open scoped MatrixGroups
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
variable (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
  {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : Arithmetic.RationalCurve N Δ κ)

/-- The criterion and the classification use equivalent modularity predicates. -/
theorem isModular_iff_criterion (hg : 2 ≤ genusFF Qbar (xHFunctionFieldBar N Δ))
    (u : SectionThree.CurveAut R) :
    IsModular ι R u ↔ Criterion.Modular R ι u :=
  (isModular_iff_push ι R hg u).trans (Criterion.modular_iff_fourier R ι u).symm

/-- Theorem 5.6 as stated using the marked classification's predicate. -/
theorem criterion_on_marked (hs : -1 ∈ Δ) (h : Criterion.AdmitsPrime Δ)
    (u : SectionThree.CurveAut R) : IsModular ι R u := by
  have hg : 2 ≤ genusFF Qbar (xHFunctionFieldBar N Δ) := by
    rw [genusFF_eq_analyticGenus]
    exact h.genus
  exact (isModular_iff_criterion ι R hg u).mpr (Criterion.theorem56_marked R ι hs h u)

#print axioms isModular_iff_criterion
#print axioms criterion_on_marked
#print axioms theorem11
#print axioms corollary12
#print axioms corollary13
#print axioms Paper60.SectionThree.marked34
#print axioms corollary104
#print axioms corollary106
#print axioms Paper60.Criterion.proposition41_statement
#print axioms Paper60.Criterion.theorem56_statement
#print axioms Paper60.Criterion.paper60_criterion

end
end Paper60.MarkedCurve
