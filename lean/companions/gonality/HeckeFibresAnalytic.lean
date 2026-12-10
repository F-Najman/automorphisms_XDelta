import HeckeFibres
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Conj
import TauCeti.Analysis.Complex.Fuchsian.Compactification.Degree
import TauCeti.Analysis.Complex.Fuchsian.Compactification.FiniteHolomorphicMap

/-! Compactified analytic correspondences from projective double cosets. -/

namespace Paper60.GonalityBridge

open TauCeti AlgebraicGeometry RiemannSurface Fuchsian
open MulAction Set Subgroup Subgroup.CompactifiedQuotient
open scoped Manifold MatrixGroups Pointwise UpperHalfPlane

noncomputable section

variable {Γ D D' : Subgroup PSL(2, ℝ)} [DiscreteTopology Γ] [DiscreteTopology D]
  [DiscreteTopology D'] {g : PSL(2, ℝ)}

/-- The second projection of a double-coset correspondence, induced by the matrix
on the source quotient and followed by the inclusion into the target quotient. -/
def doubleCosetSecondMap (h' : D' ≤ Γ) [D'.IsFiniteRelIndex Γ]
    (hg : ConjAct.toConjAct g • D = D') :
    FiniteHolomorphicMap D.CompactifiedQuotient Γ.CompactifiedQuotient where
  toFun := compactifiedQuotientFiniteHolomorphicMap h' ∘ conjBiholomorph hg
  holomorphic := (compactifiedQuotientFiniteHolomorphicMap h').holomorphic.comp
    (mdifferentiable_compactifiedQuotientConj hg)
  finite_fiber := fun x ↦ by
    change ((conjBiholomorph hg) ⁻¹' ((compactifiedQuotientFiniteHolomorphicMap h') ⁻¹' {x})).Finite
    exact ((compactifiedQuotientFiniteHolomorphicMap h').finite_fiber x).preimage
      (conjBiholomorph hg).injective.injOn
  nonconstant := by
    obtain ⟨x, y, hxy⟩ := (compactifiedQuotientFiniteHolomorphicMap h').nonconstant
    exact ⟨(conjBiholomorph hg).symm x, (conjBiholomorph hg).symm y, by
      rw [Function.comp_apply, Function.comp_apply, Diffeomorph.apply_symm_apply,
        Diffeomorph.apply_symm_apply]
      exact hxy⟩

variable (h : D ≤ Γ) [D.IsFiniteRelIndex Γ] (h' : D' ≤ Γ) [D'.IsFiniteRelIndex Γ]
  (hg : ConjAct.toConjAct g • D = D')

/-- At every point of the compactified quotient, sum the images under the second
projection of the first fibre, with its local multiplicities. -/
def doubleCosetPointDivisor (x : Γ.CompactifiedQuotient) : WeilDivisor Γ.CompactifiedQuotient :=
  correspondencePointDivisor (compactifiedQuotientFiniteHolomorphicMap h)
    (doubleCosetSecondMap h' hg) x

omit [DiscreteTopology D] [DiscreteTopology D'] in
theorem doubleCosetPointDivisor_nonneg (x : Γ.CompactifiedQuotient) :
    0 ≤ doubleCosetPointDivisor h h' hg x := by
  let : DiscreteTopology D := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  exact correspondencePointDivisor_nonneg _ _ _

omit [DiscreteTopology D] [DiscreteTopology D'] in
theorem finite_reverse_support_doubleCosetPointDivisor (z : Γ.CompactifiedQuotient) :
    {x | z ∈ (doubleCosetPointDivisor h h' hg x).support}.Finite := by
  let : DiscreteTopology D := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  exact finite_reverse_support_correspondencePointDivisor _ _ _

omit [DiscreteTopology D] [DiscreteTopology D'] in
/-- On the interior, the support is exactly the image of the orbit under the projective
double coset represented by `g`. -/
theorem mem_support_doubleCosetPointDivisor_ofQuotient
    (z : ℍ) (w : Γ.CompactifiedQuotient) :
    w ∈ (doubleCosetPointDivisor h h' hg (.ofQuotient (Quotient.mk'' z))).support ↔
      ∃ γ : Γ, w = .ofQuotient (Quotient.mk'' (g • (γ • z))) := by
  let : DiscreteTopology D := DiscreteTopology.of_subset ‹DiscreteTopology Γ› h
  rw [doubleCosetPointDivisor, mem_support_correspondencePointDivisor]
  constructor
  · rintro ⟨y, ha, hb⟩
    cases y with
    | ofCusp c => cases ha
    | ofQuotient q =>
      induction q using Quotient.inductionOn' with
      | h t =>
        change ofQuotient (Quotient.mk'' t) = ofQuotient (Quotient.mk'' z) at ha
        obtain ⟨γ, rfl⟩ :=
          mem_orbit_iff.mp (orbitRel_apply.mp (Quotient.exact (ofQuotient_injective ha)))
        exact ⟨γ, hb.symm⟩
  · rintro ⟨γ, rfl⟩
    refine ⟨.ofQuotient (Quotient.mk'' (γ • z)), ?_, rfl⟩
    exact congrArg ofQuotient (Quotient.sound (orbitRel_apply.mpr (mem_orbit z γ)))

omit [DiscreteTopology D'] in
/-- The degree at each point is the relative index of the first projection subgroup.
This uses the local multiplicities of the actual compactified quotient map. -/
theorem degree_doubleCosetPointDivisor (x : Γ.CompactifiedQuotient) :
    WeilDivisor.degree (doubleCosetPointDivisor h h' hg x) = ((D.subgroupOf Γ).index : ℤ) := by
  let a := compactifiedQuotientFiniteHolomorphicMap h
  rw [doubleCosetPointDivisor, correspondencePointDivisor, WeilDivisor.degree_pushforward,
    divisorPullback_ofPoint, WeilDivisor.degree_ofFinsetWithMultiplicity]
  exact_mod_cast ((fiberMultiplicitySum_eq_sum (a.finite_fiber x)).symm.trans
    (fiberMultiplicitySum_compactifiedQuotientMap h x))

end

end Paper60.GonalityBridge
