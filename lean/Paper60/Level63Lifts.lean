import Paper60.Level63Genus
import Paper60.DoubleCover
import TauCeti.Analysis.Complex.RiemannSurface.FunctionField.PointSeparation

/-! The meromorphic function fields of the actual level-63 double cover in Proposition 9.1. -/

namespace Paper60

open TauCeti.RiemannSurface
open MeromorphicFunction
open scoped Manifold

noncomputable section

/-- The extension degree for a finite holomorphic map of compact Riemann surfaces.
The given algebra structure is pullback of meromorphic functions along `π`. -/
theorem finrank_meromorphicFunction_eq_degree
    {X Y : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
    [CompactSpace X] [T2Space X] [ConnectedSpace X]
    [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
    [CompactSpace Y] [T2Space Y] [ConnectedSpace Y]
    (π : FiniteHolomorphicMap X Y)
    [Algebra (MeromorphicFunction Y) (MeromorphicFunction X)]
    (hp : algebraMap (MeromorphicFunction Y) (MeromorphicFunction X) =
      (comapₐ π π.holomorphic π.nonconstant).toRingHom) :
    Module.finrank (MeromorphicFunction Y) (MeromorphicFunction X) = degree π := by
  obtain ⟨β, -⟩ := exists_finiteHolomorphicMap_degree_le_analyticGenus_add_one (X := Y)
  let F := β.comp π
  let := ((comapₐ β β.holomorphic β.nonconstant).comp ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  let := ((comapₐ F F.holomorphic F.nonconstant).comp ratFuncEquiv.toAlgHom).toRingHom.toAlgebra
  have : IsScalarTower (RatFunc ℂ) (MeromorphicFunction Y) (MeromorphicFunction X) :=
    .of_algebraMap_eq fun t => by
      rw [hp]
      apply MeromorphicFunction.ext
      intro x
      rfl
  have ht := Module.finrank_mul_finrank (RatFunc ℂ) (MeromorphicFunction Y) (MeromorphicFunction X)
  rw [finrank_ratFunc_eq_degree β rfl, finrank_ratFunc_eq_degree F rfl, degree_comp] at ht
  exact Nat.eq_of_mul_eq_mul_left (degree_pos β) ht

namespace Level63

abbrev BaseField := MeromorphicFunction (Analytic.Curve (CongruenceSubgroup.Gamma0 63))

abbrev CoverField := MeromorphicFunction (Analytic.Curve (gammaDelta 63 delta63))

/-- The embedding `ℂ(X₀(63)) → ℂ(X_Δ(63))` induced by the forgetful map. -/
def pullback : BaseField →ₐ[ℂ] CoverField :=
  comapₐ level63Forgetful level63Forgetful.holomorphic level63Forgetful.nonconstant

instance pullbackAlgebra : Algebra BaseField CoverField := pullback.toRingHom.toAlgebra

instance : IsScalarTower ℂ BaseField CoverField :=
  .of_algebraMap_eq fun c => (pullback.commutes c).symm

/-- The meromorphic field extension of the exceptional cover has dimension two. -/
theorem finrank_coverField : Module.finrank BaseField CoverField = 2 := by
  let _ := (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let _ := (CongruenceSubgroup.Gamma0 63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact (finrank_meromorphicFunction_eq_degree level63Forgetful rfl).trans level63Forgetful_degree

instance : Algebra.IsQuadraticExtension BaseField CoverField := ⟨finrank_coverField⟩

/-- A single nonsquare meromorphic function on `X₀(63)` controls lifts of all complex
automorphisms of its function field to the actual exceptional cover. -/
theorem functionField_lifting :
    ∃ d : BaseField, ¬ IsSquare d ∧ Nonempty (CoverField ≃ₐ[BaseField] DoubleCover.Cover d) ∧
      ∀ a : BaseField ≃ₐ[ℂ] BaseField,
        (Nonempty (DoubleCover.GeometricLifts CoverField a) ↔ IsSquare (a d / d)) ∧
        (IsSquare (a d / d) → Nat.card (DoubleCover.GeometricLifts CoverField a) = 2) :=
  DoubleCover.geometric_quadratic_extension_lifting (by
    simpa only [map_ofNat, map_zero] using
      (algebraMap ℂ BaseField).injective.ne (by norm_num : (2 : ℂ) ≠ 0))

/-- The divisor of every Kummer radicand presenting this cover has even coefficient at
every point of `X₀(63)`, including every cusp. -/
theorem even_order_of_kummer_presentation {d : BaseField}
    (p : CoverField ≃ₐ[BaseField] DoubleCover.Cover d)
    (y : Analytic.Curve (CongruenceSubgroup.Gamma0 63)) :
    ∃ n : ℤ, order y d = ((n + n : ℤ) : WithTop ℤ) := by
  let _ := (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  obtain ⟨x, rfl⟩ := level63Forgetful.surjective y
  let s := p.symm QuadraticAlgebra.omega
  have hs : s ≠ 0 := by
    change p.symm QuadraticAlgebra.omega ≠ 0
    intro he
    have he' := p.symm.injective (he.trans (map_zero p.symm).symm)
    simpa using congrArg QuadraticAlgebra.im he'
  have hsq : s * s = pullback d := by
    apply p.injective
    change p (p.symm QuadraticAlgebra.omega * p.symm QuadraticAlgebra.omega) =
      p (algebraMap BaseField CoverField d)
    rw [map_mul, AlgEquiv.apply_symm_apply, p.commutes]
    exact QuadraticAlgebra.omega_mul_omega_eq_mk
  obtain ⟨n, hn⟩ := WithTop.ne_top_iff_exists.mp ((order x).ne_top_iff.mpr hs)
  have ho : order x (pullback d) = order (level63Forgetful x) d := by
    simpa only [pullback, comapₐ_apply, order_apply, level63Forgetful_unramified,
      Nat.cast_one, mul_one] using
      meromorphicOrderAt_finitePart_comap level63Forgetful level63Forgetful.holomorphic
        level63Forgetful.nonconstant d x
  refine ⟨n, ?_⟩
  rw [← ho, ← hsq, AddValuation.map_mul, ← hn, WithTop.coe_add]

end Level63
end
end Paper60
