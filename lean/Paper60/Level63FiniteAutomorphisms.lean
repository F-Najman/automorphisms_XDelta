import Paper60.Level63LiftDescent
import Paper60.AutomorphismTables
import TauCeti.Analysis.Complex.RiemannSurface.Differential.Residue.Duality
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus

/-! # Genus and finiteness of the automorphism group of the level-63 curve -/

namespace Paper60.MeromorphicComparison
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface MeromorphicFunction
open scoped Manifold

noncomputable section

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

/-- At a single point the algebraic and analytic Riemann–Roch spaces have the same dimension. -/
theorem dim_place_eq_finrank_divisorSections (x : X) (n : ℤ) :
    Divisor.dim (n • WeilDivisor.ofPoint (place x)) =
      Module.finrank ℂ (divisorSections (n • WeilDivisor.ofPoint x) ⊤) := by
  let D := n • WeilDivisor.ofPoint x
  let E := n • WeilDivisor.ofPoint (place x)
  have hc (y : X) : E.coeff (place y) = D.coeff y := by
    by_cases h : y = x
    · subst y
      simp [E, D]
    · have h' : place y ≠ place x := place_injective.ne h
      simp [E, D, WeilDivisor.coeff_ofPoint_of_ne h, WeilDivisor.coeff_ofPoint_of_ne h']
  have he : riemannRochSpace E = (divisorSections.toMeromorphic D).range := by
    ext f
    by_cases hf : f = 0
    · subst f
      simp
    rw [mem_riemannRochSpace_iff_neg_le_ord hf, divisorSections.mem_range_toMeromorphic_iff]
    constructor
    · intro h y
      rw [← coe_ord_place y hf, WithTop.coe_le_coe]
      change -D.coeff y ≤ _
      rw [← hc y]
      exact h (place y)
    · intro h P
      obtain ⟨y, rfl⟩ := placeEquiv.surjective P
      change -E.coeff (place y) ≤ (place y).ord f
      rw [hc, ← WithTop.coe_le_coe, coe_ord_place y hf]
      exact h y
  change Module.finrank ℂ (riemannRochSpace E) = _
  rw [he]
  exact (LinearEquiv.ofInjective _ (divisorSections.toMeromorphic_injective D)).finrank_eq.symm

/-- The algebraic genus of the full meromorphic function field equals the analytic genus.
Compare Riemann–Roch at a divisor supported at one point of sufficiently high degree. -/
theorem genus_meromorphicFunction_eq_analyticGenus :
    TauCeti.genus ℂ (MeromorphicFunction X) = analyticGenus X := by
  let x : X := Classical.arbitrary X
  let g := TauCeti.genus ℂ (MeromorphicFunction X)
  let a := analyticGenus X
  let n : ℤ := 2 * (g + a : ℕ)
  let E := n • WeilDivisor.ofPoint (place x)
  let D := n • WeilDivisor.ofPoint x
  have hd : WeilDivisor.degree D = n := by simp [D]
  have he : Divisor.degree E = n := by simp [E]
  have hhi : 2 * (g : ℤ) - 1 ≤ Divisor.degree E := by rw [he]; dsimp [n]; omega
  have hva : 2 * (a : ℤ) - 2 < WeilDivisor.degree D := by rw [hd]; dsimp [n]; omega
  have : Subsingleton (divisorCechCohomology D 1) := subsingleton_divisorCechCohomology_one_of_degree_gt hva
  have halg := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    isFunctionField isIntegrallyClosedIn_of_isAlgClosed hhi
  have han := finrank_divisorSheaf_euler_characteristic D
  have hzero : Module.finrank ℂ (divisorCechCohomology D 1) = 0 :=
    Module.finrank_zero_of_subsingleton
  rw [hzero, Nat.cast_zero, sub_zero, hd] at han
  change (Module.finrank ℂ (divisorSections D ⊤) : ℤ) = n + 1 - a at han
  rw [show Divisor.dim E = Module.finrank ℂ (divisorSections D ⊤) from
    dim_place_eq_finrank_divisorSections x n, he, han] at halg
  change g = a
  change n + 1 - (a : ℤ) = n + 1 - (g : ℤ) at halg
  omega

end
end Paper60.MeromorphicComparison

namespace Paper60.Level63
open TauCeti TauCeti.RiemannSurface
open scoped Manifold
noncomputable section

local instance : CompactSpace CoverCurve :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
local instance : FiniteCWType CoverCurve :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient

theorem coverField_genus : TauCeti.genus ℂ CoverField = 9 :=
  MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
    ((analyticGenus_eq_genus (X := CoverCurve)).trans gammaDelta63_genus)

/-- The automorphism group of the actual compact modular curve is finite. -/
instance finiteCoverAut : Finite CoverAut := by
  have : Finite (CoverField ≃ₐ[ℂ] CoverField) := finite_algEquiv_of_two_le_genus
    MeromorphicFunction.isFunctionField isIntegrallyClosedIn_of_isAlgClosed
    (fun _ ↦ Nat.cast_injective.injOn) (by rw [coverField_genus]; decide)
  exact Finite.of_injective _ (MeromorphicComparison.comapEquiv (X := CoverCurve) (Y := CoverCurve)).injective

theorem card_cover_and_nonmodular_lower (e : Fin 96 ↪ CoverAut) :
    96 ≤ Nat.card CoverAut ∧ 48 ≤ Nat.card {u : CoverAut // ¬ Analytic.IsModular u} := by
  classical
  have he : 96 ≤ Nat.card CoverAut := by
    simpa using Nat.card_le_card_of_injective e e.injective
  have h := Nat.card_congr (Equiv.sumCompl (fun u : CoverAut ↦ Analytic.IsModular u))
  rw [Nat.card_sum, level63_modularAut_count] at h
  exact ⟨he, by omega⟩

end
end Paper60.Level63
