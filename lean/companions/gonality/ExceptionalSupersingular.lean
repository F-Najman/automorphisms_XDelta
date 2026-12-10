import ExceptionalSupersingularGroup
import Paper63Standalone34

/-! The 2880 Frobenius-fixed supersingular sections on the actual arithmetic special fibre. -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open SectionFive SectionFive.GoodPrime Theorem13 Theorem12FullLevel
open IgusaTameAction IgusaPrincipalMass IgusaFullLevelUniversal IgusaMarkedTower
open Paper63Standalone34
open scoped MatrixGroups

namespace Paper60.ExceptionalSupersingular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 2600
set_option maxHeartbeats 700000

attribute [local irreducible] levelGroup
local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev good : ¬ (11 : ℕ) ∣ 630 := by decide
abbrev fine : 4 ≤ (630 : ℕ) := by decide

abbrev model := arithmeticXGStructure 630 11 levelGroup good fine
abbrev residueCurve := Theorem11.primeGeometricFibre 11 model
abbrev StructureMap := Theorem11.primeGeometricStructure 11 model
abbrev geometricFrobenius := Theorem11.primeFrobenius 11 2 model
abbrev SSPoint := SupersingularPoints 630 11 levelGroup good fine

private theorem scalar_eleven_mem :
    Matrix.GeneralLinearGroup.scalar (Fin 2) (u 630 11 good) ∈ levelGroup := by
  apply scalar_mem
  change ExceptionalCusps.reductionFive (11 : ZMod 630) ^ 2 = 1
  rw [map_ofNat]
  decide +kernel

/-- The finite-j morphism forgets any scalar that belongs to the level group. -/
private theorem diamond_trivial_on_fullLevel (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hgood : ¬ p ∣ N) (hfine : 4 ≤ N)
    (hs : Matrix.GeneralLinearGroup.scalar (Fin 2) (u N p hgood) ∈ G) :
    geometricFullToXG N p G hgood hfine ≫ (geometricDiamond N p G hgood hfine).hom =
      geometricFullToXG N p G hgood hfine := by
  have h : geometricFullToXG N p G hgood hfine ≫ (geometricDiamond N p G hgood hfine).hom =
      (schemeIso (hnΩ N p hgood) (h3 N hfine)
        (Matrix.GeneralLinearGroup.scalar (Fin 2) (u N p hgood))).hom ≫
        geometricFullToXG N p G hgood hfine := by
    apply pullback.hom_ext
    · simp only [Category.assoc, geometricDiamond_fst, geometricFullToXG_fst,
        geometricFullToXG_fst_assoc, coarseToResidue_diamond, coarseDiamond,
        coarseProjection_scalarMap_assoc, schemeIso_baseChangeProjection_assoc]
    · simp only [Category.assoc, geometricDiamond_over, geometricFullToXG_snd, schemeIso_over]
  exact h.trans (geometricFullToXG_invariant N p G hgood hfine ⟨_, hs⟩)

private theorem supersingular_fixed_of_scalar (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hgood : ¬ p ∣ N) (hfine : 4 ≤ N)
    (hs : Matrix.GeneralLinearGroup.scalar (Fin 2) (u N p hgood) ∈ G)
    (z : SupersingularPoints N p G hgood hfine) :
    z.val ≫ Theorem11.primeFrobenius p 2 (arithmeticXGStructure N p G hgood hfine) = z.val := by
  rw [frobenius_agrees_at_supersingular N p G hgood hfine]
  obtain ⟨W, α, hα⟩ := z.property
  rw [← hα, Category.assoc, diamond_trivial_on_fullLevel N p G hgood hfine hs]

private theorem exists_supersingular_embedding (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hgood : ¬ p ∣ N) (hfine : 4 ≤ N)
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
    (n : ℕ) (hn : (n : ℚ) ≤ ((p : ℚ) - 1) * G.index / 12) :
    Nonempty (Fin n ↪ SupersingularPoints N p G hgood hfine) := by
  classical
  obtain ⟨A, hA, _⟩ := lemma34 N p G hgood hfine hs hd
  have hcard : n ≤ Fintype.card A := by
    rw [Fintype.card_coe]
    exact_mod_cast hn.trans hA
  let e : Fin n ↪ Fin (Fintype.card A) := ⟨Fin.castLE hcard, Fin.castLE_injective hcard⟩
  exact ⟨e.trans ((Fintype.equivFin A).symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩)⟩

/-- There are `n` supersingular sections at distinct geometric closed points,
fixed by the square of the prime Frobenius on the arithmetic special fibre. -/
def HasFixedSupersingularSections (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hgood : ¬ p ∣ N) (hfine : 4 ≤ N) (n : ℕ) : Prop :=
  let Ω := AlgebraicClosure (IsLocalRing.ResidueField (DVR p))
  let f := arithmeticXGStructure N p G hgood hfine
  ∃ z : Fin n → SupersingularPoints N p G hgood hfine,
    Function.Injective (fun i => (z i).val (IsLocalRing.closedPoint Ω)) ∧
    (∀ i, (z i).val ≫ Theorem11.primeGeometricStructure p f = 𝟙 _) ∧
    (∀ i, (z i).val ≫ Theorem11.primeFrobenius p 2 f = (z i).val)

private theorem exists_supersingular_sections (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (GL (Fin 2) (ZMod N))) (hgood : ¬ p ∣ N) (hfine : 4 ≤ N)
    (hs : (-1 : GL (Fin 2) (ZMod N)) ∈ G)
    (hd : G.map Matrix.GeneralLinearGroup.det = ⊤)
    (hscalar : Matrix.GeneralLinearGroup.scalar (Fin 2) (u N p hgood) ∈ G)
    (n : ℕ) (hn : (n : ℚ) ≤ ((p : ℚ) - 1) * G.index / 12) :
    HasFixedSupersingularSections N p G hgood hfine n := by
  unfold HasFixedSupersingularSections
  dsimp only
  obtain ⟨z⟩ := exists_supersingular_embedding N p G hgood hfine hs hd n hn
  let hover (i : Fin n) := supersingularPoint_over N p G hgood hfine (z i)
  refine ⟨z, ?_, hover, fun i => supersingular_fixed_of_scalar N p G hgood hfine hscalar (z i)⟩
  intro i j h
  have := isIso_residueFieldMap_of_section (hover i)
    (IsLocalRing.closedPoint (AlgebraicClosure (IsLocalRing.ResidueField (DVR p))))
  exact z.injective (Subtype.ext
    (hom_ext_of_isIso_residueFieldMap ((hover i).trans (hover j).symm) h))

set_option backward.isDefEq.respectTransparency true
private theorem mass_for_index (index : ℕ) (h : index = 3456) :
    (2880 : ℚ) ≤ ((11 : ℚ) - 1) * index / 12 := by
  subst index
  norm_num

private theorem mass_bound : (2880 : ℚ) ≤ ((11 : ℚ) - 1) * levelGroup.index / 12 :=
  mass_for_index levelGroup.index index_levelGroup

/-- At least 2880 distinct supersingular sections on the actual conductor-five
geometric special fibre are fixed by the square of prime Frobenius. -/
theorem exists_fixed_sections :
    HasFixedSupersingularSections 630 11 levelGroup good fine 2880 :=
  exists_supersingular_sections 630 11 levelGroup good fine
    neg_one_mem full_determinant scalar_eleven_mem 2880 mass_bound

#print axioms exists_fixed_sections

end
end Paper60.ExceptionalSupersingular
