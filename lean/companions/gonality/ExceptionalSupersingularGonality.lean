import ExceptionalSupersingular
import ExceptionalCuspsGonality
import ExceptionalSupersingularPrimeBound
import Theorem13bCompactInvariantArithmetic
import Theorem13bGoodReduction
import Theorem13bCriterionDimension

/-! The geometric bound on the actual conductor-five arithmetic special fibre,
conditional on realization of the cusp columns on that fibre. -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open GonalityDensity GonalitySpecialization IsLocalRing
open SectionFive SectionFive.GoodPrime Theorem13 Paper63Standalone34

namespace Paper60.ExceptionalSupersingular

open ExceptionalCusps

noncomputable section

set_option maxRecDepth 3500
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false

section Model

variable (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod N)))
    (hgood : ¬ p ∣ N) (hfine : 4 ≤ N)

local notation "f" => arithmeticXGStructure N p G hgood hfine
local notation "Ω" => AlgebraicClosure (ResidueField (DVR p))
local notation "C" => Theorem11.primeGeometricFibre p f
local notation "c" => Theorem11.primeGeometricStructure p f
local notation "F" => Theorem11.primeFrobenius p 2 f

/-- Realization of the primitive orbit representatives as cusp sections,
including their Frobenius action and disjointness from supersingular sections. -/
structure CuspComparisonForModel where
  center : PrimitiveColumn → (Spec (.of Ω) ⟶ C)
  section_isOver : ∀ i, center (cuspColumn i) ≫ c = 𝟙 _
  orbitInvariant : ∀ i, CuspBorelRel (cuspColumn i).val (frobeniusColumn (cuspColumn i)).val →
    center (cuspColumn i) = center (frobeniusColumn (cuspColumn i))
  orbitDetecting : ∀ i j, center (cuspColumn i) (closedPoint Ω) =
    center (cuspColumn j) (closedPoint Ω) → CuspBorelRel (cuspRep i) (cuspRep j)
  frobeniusEquivariant : ∀ i, center (frobeniusColumn (cuspColumn i)) =
    center (cuspColumn i) ≫ F
  disjoint : ∀ (z : SupersingularPoints N p G hgood hfine) i,
    z.val (closedPoint Ω) ≠ center (cuspColumn i) (closedPoint Ω)

/-- A lower bound on geometric gonality of the model's special fibre. -/
def SpecialFibreGonalityAtLeast [GeometricallyIntegral f] (d : ℕ) : Prop :=
  d ≤ fieldMorphismGonality c

private theorem gonality_of_cusp_comparison
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    {n d : ℕ} (hss : HasFixedSupersingularSections N p G hgood hfine n)
    (hThreshold : ∀ g : ℕ, Fintype.card (Fin n ⊕ CuspLabel) ≤ (p ^ 2 + 1) * g → d ≤ g)
    (comparison : CuspComparisonForModel N p G hgood hfine) :
    SpecialFibreGonalityAtLeast N p G hgood hfine d := by
  let cusp : CuspLabel → (Spec (.of Ω) ⟶ C) := comparison.center ∘ cuspColumn
  have hinj : Function.Injective (fun i => cusp i (closedPoint Ω)) :=
    fun i j h => cuspRep_separated (comparison.orbitDetecting i j h)
  have hAgree : ∀ i, cusp i = cusp i ≫ F :=
    fun i => (comparison.orbitInvariant i (cuspRep_frobenius i)).trans
      (comparison.frobeniusEquivariant i)
  exact hThreshold _ (fixed_sum_bound N p G hgood hfine hss cusp
    comparison.section_isOver hinj hAgree comparison.disjoint)

end Model

private theorem threshold_from_card (d : ℕ)
    (h : Fintype.card (Fin 2880 ⊕ CuspLabel) ≤ (11 ^ 2 + 1) * d) : 25 ≤ d := by
  rw [Fintype.card_sum, Fintype.card_fin, card_labels] at h
  norm_num at h
  omega

attribute [local irreducible] levelGroup
set_option backward.isDefEq.respectTransparency true

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local instance : IsProper model := arithmeticXG_proper 630 11 levelGroup good fine
local instance : Smooth (pullback.snd model (Spec.algebraMap (DVR 11) (ResidueField (DVR 11)))) :=
  arithmeticXG_special_smooth 630 11 levelGroup good fine
local instance : GeometricallyIntegral model :=
  arithmeticXG_geometricallyIntegral 630 11 levelGroup good fine full_determinant
local instance : SmoothOfRelativeDimension 1 model :=
  arithmeticXG_smoothOfRelativeDimension_of_closed_smooth 630 11 levelGroup good fine full_determinant

/-- The arithmetic comparison needed for the conductor-five quotient at level 630. -/
abbrev ActualCuspComparison := CuspComparisonForModel 630 11 levelGroup good fine

/-- The actual special fibre has geometric gonality at least 25 once its cusp
sections have been identified with the primitive column orbits. -/
theorem geometric_gonality_of_actual_cusps (comparison : ActualCuspComparison) :
    SpecialFibreGonalityAtLeast 630 11 levelGroup good fine 25 :=
  gonality_of_cusp_comparison 630 11 levelGroup good fine exists_fixed_sections
    threshold_from_card comparison

#print axioms geometric_gonality_of_actual_cusps

end
end Paper60.ExceptionalSupersingular
