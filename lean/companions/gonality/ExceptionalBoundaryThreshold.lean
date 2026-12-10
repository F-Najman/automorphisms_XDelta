import ExceptionalSupersingular
import ExceptionalSupersingularPrimeBound
import Theorem13bCompactInvariantArithmetic
import Theorem13bGoodReduction
import Theorem13bCriterionDimension

/-! The exact number of additional fixed sections needed for the strict bound. -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open GonalityDensity GonalitySpecialization IsLocalRing
open SectionFive SectionFive.GoodPrime Theorem13 Paper63Standalone34

namespace Paper60.ExceptionalSupersingular

noncomputable section

set_option maxRecDepth 6000
set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false

open scoped MatrixGroups in
private theorem supersingular_mem_fullLevel_range
    (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
    (hg : ¬ p ∣ N) (hl : 4 ≤ N) (z : SupersingularPoints N p G hg hl) :
    z.val (closedPoint (AlgebraicClosure (ResidueField (DVR p)))) ∈
      Set.range (geometricFullToXG N p G hg hl) := by
  obtain ⟨W, α, he⟩ := z.property
  refine ⟨IgusaPrincipalMass.classifyFullLevel (N := N) α (closedPoint _), ?_⟩
  exact congrArg (fun m => m (closedPoint _)) he

open scoped MatrixGroups in
/-- Each section is outside the image of the geometric full-level moduli scheme. -/
def IsBoundaryFamily (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
    (hg : ¬ p ∣ N) (hl : 4 ≤ N) {I : Type}
    (b : I → (Spec (.of (AlgebraicClosure (ResidueField (DVR p)))) ⟶
      Theorem11.primeGeometricFibre p (arithmeticXGStructure N p G hg hl))) : Prop :=
  ∀ i, b i (closedPoint _) ∉ Set.range (geometricFullToXG N p G hg hl)

open scoped MatrixGroups in
private theorem supersingular_disjoint_of_not_mem_fullLevel_range
    (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
    (hg : ¬ p ∣ N) (hl : 4 ≤ N) {I : Type}
    (b : I → (Spec (.of (AlgebraicClosure (ResidueField (DVR p)))) ⟶
      Theorem11.primeGeometricFibre p (arithmeticXGStructure N p G hg hl)))
    (hBoundary : IsBoundaryFamily N p G hg hl b) :
    ∀ (z : SupersingularPoints N p G hg hl) i, z.val (closedPoint _) ≠ b i (closedPoint _) := by
  intro z i h
  unfold IsBoundaryFamily at hBoundary
  apply hBoundary i
  rw [← h]
  exact supersingular_mem_fullLevel_range N p G hg hl z

open scoped MatrixGroups in
private theorem fixed_supersingular_bound
    (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
    (hg : ¬ p ∣ N) (hl : 4 ≤ N)
    [IsProper (arithmeticXGStructure N p G hg hl)]
    [SmoothOfRelativeDimension 1 (arithmeticXGStructure N p G hg hl)]
    [GeometricallyIntegral (arithmeticXGStructure N p G hg hl)]
    {n : ℕ} (hss : HasFixedSupersingularSections N p G hg hl n) :
    n ≤ (p ^ 2 + 1) * fieldMorphismGonality
      (Theorem11.primeGeometricStructure p (arithmeticXGStructure N p G hg hl)) := by
  obtain ⟨ss, hinj, hover, hfixed⟩ := hss
  have hc := fixed_sections_bound (p := p) (e := 2) (arithmeticXGStructure N p G hg hl) (by decide)
    (fun i => (ss i).val) hover hinj (fun i => (hfixed i).symm)
  rw [Fintype.card_fin] at hc
  exact hc

open scoped MatrixGroups in
private theorem fixed_boundary_bound
    (N p : ℕ) [NeZero N] [Fact p.Prime] (G : Subgroup (GL (Fin 2) (ZMod N)))
    (hg : ¬ p ∣ N) (hl : 4 ≤ N)
    [IsProper (arithmeticXGStructure N p G hg hl)]
    [SmoothOfRelativeDimension 1 (arithmeticXGStructure N p G hg hl)]
    [GeometricallyIntegral (arithmeticXGStructure N p G hg hl)]
    {n : ℕ} (hss : HasFixedSupersingularSections N p G hg hl n)
    {I : Type} [Fintype I]
    (b : I → (Spec (.of (AlgebraicClosure (ResidueField (DVR p)))) ⟶
      Theorem11.primeGeometricFibre p (arithmeticXGStructure N p G hg hl)))
    (hOver : ∀ i, b i ≫
      Theorem11.primeGeometricStructure p (arithmeticXGStructure N p G hg hl) = 𝟙 _)
    (hInj : Function.Injective (fun i => b i (closedPoint _)))
    (hFixed : ∀ i, b i = b i ≫ Theorem11.primeFrobenius p 2 (arithmeticXGStructure N p G hg hl))
    (hBoundary : IsBoundaryFamily N p G hg hl b) :
    Fintype.card (Fin n ⊕ I) ≤ (p ^ 2 + 1) * fieldMorphismGonality
      (Theorem11.primeGeometricStructure p (arithmeticXGStructure N p G hg hl)) :=
  fixed_sum_bound N p G hg hl hss b hOver hInj hFixed
    (supersingular_disjoint_of_not_mem_fullLevel_range N p G hg hl b hBoundary)

private theorem threshold_twenty_four {d : ℕ}
    (h : 2880 ≤ (11 ^ 2 + 1) * d) : 24 ≤ d := by
  norm_num at h
  omega

private theorem threshold_twenty_five {d : ℕ}
    (h : Fintype.card (Fin 2880 ⊕ Fin 49) ≤ (11 ^ 2 + 1) * d) : 25 ≤ d := by
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h
  norm_num at h
  omega

attribute [local irreducible] levelGroup geometricFullToXG
set_option backward.isDefEq.respectTransparency true

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩
local notation "Ω₁₁" => AlgebraicClosure (ResidueField (DVR 11))
local instance : IsProper model := arithmeticXG_proper 630 11 levelGroup good fine
local instance : Smooth (pullback.snd model (Spec.algebraMap (DVR 11) (ResidueField (DVR 11)))) :=
  arithmeticXG_special_smooth 630 11 levelGroup good fine
local instance : GeometricallyIntegral model :=
  arithmeticXG_geometricallyIntegral 630 11 levelGroup good fine full_determinant
local instance : SmoothOfRelativeDimension 1 model :=
  arithmeticXG_smoothOfRelativeDimension_of_closed_smooth 630 11 levelGroup good fine full_determinant

/-- The supersingular points alone give an unconditional bound on the actual special fibre. -/
theorem geometric_gonality_at_least_twenty_four : 24 ≤ fieldMorphismGonality StructureMap :=
  threshold_twenty_four (fixed_supersingular_bound 630 11 levelGroup good fine exists_fixed_sections)

/-- Any 49 distinct fixed boundary sections suffice. -/
theorem geometric_gonality_of_49_boundary_sections
    (b : Fin 49 → (Spec (.of Ω₁₁) ⟶ residueCurve))
    (hOver : ∀ i, b i ≫ StructureMap = 𝟙 _)
    (hInj : Function.Injective (fun i => b i (closedPoint Ω₁₁)))
    (hFixed : ∀ i, b i = b i ≫ geometricFrobenius)
    (hBoundary : IsBoundaryFamily 630 11 levelGroup good fine b) :
    25 ≤ fieldMorphismGonality StructureMap := by
  have hc := fixed_boundary_bound 630 11 levelGroup good fine exists_fixed_sections
    (I := Fin 49) b hOver hInj hFixed hBoundary
  exact threshold_twenty_five hc

#print axioms geometric_gonality_at_least_twenty_four
#print axioms geometric_gonality_of_49_boundary_sections

end
end Paper60.ExceptionalSupersingular
