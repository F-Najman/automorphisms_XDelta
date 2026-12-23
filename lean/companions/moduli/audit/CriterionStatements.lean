import Paper60Criterion

/-! Literal statements for review. These examples use no names for the
three tests, the correspondence predicate or the modularity predicate. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency.types false

open Paper60 Paper60.Arithmetic Paper60.OneCorrespondence Paper60.SectionThree
open Paper60.OggHecke Paper60.OggPort Paper60.Hecke Paper60.SectionSeven
open Paper60.Weighted Paper60.IndependentWork.HeckeInclusion Paper60.CMComparison
open NeronModelInfra TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Classical

noncomputable section
namespace Exact
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "K" => AlgebraicClosure ℚ
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable {κ : CyclotomicField N ℚ →ₐ[ℚ] K} (R : RationalCurve N Δ κ)
local notation "P" => SchemeHomOver Arithmetic.base R.model.toBase

/-- Proposition 4.1 for any simultaneous eigenbasis. -/
example (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    {I : Type} [Fintype I] (b : Module.Basis I ℂ (SH Γ)) (a : I → ℕ → ℂ)
    (hb : Criterion.Basis.AllGood Δ b a)
    (h :
      (2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < Analytic.genus Γ - 1 ∧
        ((ℓ : ℝ) + 1)^2 < ∑ i, ‖a i ℓ‖ ^ 2) ∨
      ((ℓ : ℝ) + 1)^2 <
        (∑ i : {i // b i ∈ nonCMSubspace Δ}, ‖a i.val ℓ‖ ^ 2) -
        (∑ i : {i // b i ∈ cmSubspaceDelta N Δ}, ‖a i.val ℓ‖ ^ 2) ∨
      (2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < Analytic.genus Γ - 1 ∧
        2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X)))
    (u : CurveAut R) (σ : K ≃ₐ[ℚ] K)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (x : P) :
    onPoints R ℓ (Finsupp.single (points R u x) 1) =
      Finsupp.mapDomain (act R σ ∘ points R u ∘ act R σ⁻¹) (onPoints R ℓ (Finsupp.single x 1)) :=
  Criterion.proposition41 R hg hs ((Criterion.tests_basis hg hb.good).mpr h) u σ hσ x

/-- Theorem 5.6 with no chosen model, basis, genus bound or descent witness. -/
example (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (h : ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ N ∧ (
      (2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < Analytic.genus Γ - 1 ∧
        ((ℓ : ℝ) + 1)^2 < classicalCMNorm Δ ℓ + classicalNonCMNorm Δ ℓ) ∨
      ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ ∨
      (2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < Analytic.genus Γ - 1 ∧
        2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))))
    (u : Analytic.Aut Γ) :
    ∃ γ : Subgroup.normalizer (Analytic.projectiveGroup Γ : Set PSL(2, ℝ)),
      Analytic.normalizerAut γ = u :=
  Criterion.theorem56 hs h u

end Exact
end

#print axioms Paper60.Criterion.proposition41_statement
#print axioms Paper60.Criterion.theorem56_statement
