import Paper60.Exceptional37Work.Intermediate
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import TauCeti.Analysis.Complex.RiemannSurface.Genus

/-! # `X_Δ₃₇(37)` has genus four, and finitely many automorphisms

Riemann–Hurwitz for the unramified degree-three map `X_Δ₃₇(37) → X₀(37)`:
`2 g - 2 = 3 (2 · 2 - 2) + 0`. -/

namespace Paper60
namespace Level37

open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

noncomputable local instance : FiniteCWType CoverCurve :=
  H.isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem analyticGenus_base : analyticGenus BaseCurve = 2 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.symm.trans field_genus

theorem ramificationDegree_forgetful : ramificationDegree forgetful = 0 :=
  (ramificationDegree_eq_zero_iff forgetful).mpr forgetful_unramified

/-- **`X_Δ₃₇(37)` has genus four** (analytic genus, via topological Riemann–Hurwitz). -/
theorem analyticGenus_cover : analyticGenus CoverCurve = 4 := by
  have h := riemannHurwitz forgetful
  let _ := forgetful.finiteCWType_codomain
  have hY : RiemannSurface.genus BaseCurve = 2 :=
    analyticGenus_eq_genus.symm.trans analyticGenus_base
  rw [ramificationDegree_forgetful, forgetful_degree] at h
  have hY' : (RiemannSurface.genus BaseCurve : ℤ) = 2 := by exact_mod_cast hY
  rw [hY'] at h
  have hX : RiemannSurface.genus (Analytic.Curve H) = 4 := by omega
  exact analyticGenus_eq_genus.trans hX

/-- The meromorphic function field of `X_Δ₃₇(37)` has genus four. -/
theorem coverField_genus : TauCeti.genus ℂ CoverField = 4 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans analyticGenus_cover

/-- **The automorphism group of `X_Δ₃₇(37)` is finite.** -/
instance finiteCoverAut : Finite (Analytic.Aut H) := by
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [coverField_genus]; decide)
  exact Finite.of_injective _
    (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)).injective

end Level37
end Paper60

#print axioms Paper60.Level37.analyticGenus_cover
#print axioms Paper60.Level37.coverField_genus
#print axioms Paper60.Level37.finiteCoverAut
