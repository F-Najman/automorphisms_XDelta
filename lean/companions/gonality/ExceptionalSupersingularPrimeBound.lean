import Theorem11
import ExceptionalSupersingular
import Theorem11Density

/-! The geometric agreement bound for an iterated Frobenius over a prime field. -/

open AlgebraicGeometry CategoryTheory Limits TauCeti TauCeti.AlgebraicGeometry
open GonalityDensity GonalitySpecialization IsLocalRing
open SectionFive SectionFive.GoodPrime Theorem13 Paper63Standalone34

namespace Paper60.ExceptionalSupersingular

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 6000
set_option maxHeartbeats 2600000

section PrimeBound

variable {p e : ℕ} [Fact p.Prime]

local notation "R" => DVR p
local notation "κ₀" => ResidueField R
local notation "Ω₀" => AlgebraicClosure κ₀

local instance : CharP κ₀ p :=
  charP_of_injective_ringHom («f» := (residueFieldIso p).symm.toRingHom)
    (residueFieldIso p).symm.injective p
local instance : CharP Ω₀ p :=
  charP_of_injective_algebraMap (algebraMap κ₀ Ω₀).injective p

/-- The geometric point bound for a family fixed by an iterated prime Frobenius. -/
theorem fixed_sections_bound {X : Scheme} (f : X ⟶ Spec (.of R))
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    (he : 0 < e) {I : Type} [Fintype I]
    (x : I → (Spec (.of Ω₀) ⟶ Theorem11.primeGeometricFibre p f))
    (hx : ∀ i, x i ≫ Theorem11.primeGeometricStructure p f = 𝟙 _)
    (hinj : Function.Injective (fun i => x i (closedPoint Ω₀)))
    (hfix : ∀ i, x i = x i ≫ Theorem11.primeFrobenius p e f) :
    Fintype.card I ≤ (p ^ e + 1) * fieldMorphismGonality (Theorem11.primeGeometricStructure p f) := by
  let k := GaloisField p e
  let : PerfectField κ₀ := PerfectField.of_ringEquiv (residueFieldIso p).symm
  let : Algebra κ₀ k :=
    ((algebraMap (ZMod p) k).comp (residueFieldIso p).toRingHom).toAlgebra
  let : Module.IsTorsionFree κ₀ Ω₀ := DivisionSemiring.to_moduleIsTorsionFree
  let ρ : k →ₐ[κ₀] Ω₀ := IsAlgClosed.lift
  let : Algebra k Ω₀ := ρ.toRingHom.toAlgebra
  have : IsScalarTower κ₀ k Ω₀ := IsScalarTower.of_algebraMap_eq fun a => (ρ.commutes a).symm
  have : IsGalois k Ω₀ := by
    let : Algebra.IsAlgebraic k Ω₀ := Algebra.IsAlgebraic.tower_top (K := κ₀) k (A := Ω₀)
    exact ⟨⟩
  let c := pullback.fst (SectionFive.residueExtensionBase («R» := R) («k» := k)) f
  have hcard : Nat.card k = p ^ e := GaloisField.card p e he.ne'
  obtain ⟨y, τ, hIso, hy, hyDistinct, hτ, hyAgree⟩ :=
    Theorem11.exists_agreement_on_residueExtension (k := k) f p e hcard
      (Theorem11.primeResidue_card p) Finset.univ x hx
      (fun i _ j _ hij h => hij (hinj h)) (𝟙 _)
      (Category.id_comp (Theorem11.primeGeometricStructure p f))
      (fun i _ => by simpa only [Category.comp_id, Theorem11.primeFrobenius] using hfix i)
  have hb := Theorem11.geometric_agreement_gonality c p e hcard he
    Finset.univ y hy hyDistinct τ hτ hyAgree
  rw [Finset.card_univ,
    fieldMorphismGonality_eq_of_isoOver (Theorem11.residueExtensionGeometricIso (k := k) (K := Ω₀) f)
      (Theorem11.residueExtensionGeometricIso_hom_over (k := k) (K := Ω₀) f)] at hb
  have hp := fieldMorphismGonality_eq_of_isoOver
    (Theorem11.residueExtensionGeometricIso (k := κ₀) (K := Ω₀) f)
    (Theorem11.residueExtensionGeometricIso_hom_over (k := κ₀) (K := Ω₀) f)
  rw [hp]
  exact hb

end PrimeBound

section AdditionalSections

set_option backward.isDefEq.respectTransparency false

variable (N p : ℕ) [NeZero N] [Fact p.Prime]
    (G : Subgroup (Matrix.GeneralLinearGroup (Fin 2) (ZMod N)))
    (hgood : ¬ p ∣ N) (hfine : 4 ≤ N)

local notation "f" => arithmeticXGStructure N p G hgood hfine
local notation "Ω₀" => AlgebraicClosure (ResidueField (DVR p))
local notation "C" => Theorem11.primeGeometricFibre p f
local notation "c" => Theorem11.primeGeometricStructure p f
local notation "F" => Theorem11.primeFrobenius p 2 f

/-- Add a second disjoint family of Frobenius-fixed sections to the supersingular
sections of the same arithmetic special fibre. -/
theorem fixed_sum_bound
    [IsProper f] [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]
    {n : ℕ} (hss : HasFixedSupersingularSections N p G hgood hfine n)
    {I : Type} [Fintype I] (x : I → (Spec (.of Ω₀) ⟶ C))
    (hx : ∀ i, x i ≫ c = 𝟙 _) (hInj : Function.Injective (fun i => x i (closedPoint Ω₀)))
    (hFixed : ∀ i, x i = x i ≫ F)
    (hDisjoint : ∀ (z : SupersingularPoints N p G hgood hfine) i,
      z.val (closedPoint Ω₀) ≠ x i (closedPoint Ω₀)) :
    Fintype.card (Fin n ⊕ I) ≤ (p ^ 2 + 1) * fieldMorphismGonality c := by
  obtain ⟨ss, hssInj, hssOver, hssFixed⟩ := hss
  let all : Fin n ⊕ I → (Spec (.of Ω₀) ⟶ C) := Sum.elim (fun i => (ss i).val) x
  have hall : ∀ i, all i ≫ c = 𝟙 _ := by
    intro i
    cases i with
    | inl a => exact hssOver a
    | inr a => exact hx a
  have hinj : Function.Injective (fun i => all i (closedPoint Ω₀)) := by
    intro i j h
    cases i with
    | inl a =>
        cases j with
        | inl b => exact congrArg Sum.inl (hssInj h)
        | inr b => exact (hDisjoint (ss a) b h).elim
    | inr a =>
        cases j with
        | inl b => exact (hDisjoint (ss b) a h.symm).elim
        | inr b => exact congrArg Sum.inr (hInj h)
  have hAgree : ∀ i, all i = all i ≫ F := by
    intro i
    cases i with
    | inl a => exact (hssFixed a).symm
    | inr a => exact hFixed a
  exact fixed_sections_bound (p := p) (e := 2) f (by decide) all hall hinj hAgree

end AdditionalSections

#print axioms fixed_sections_bound
#print axioms fixed_sum_bound

end
end Paper60.ExceptionalSupersingular
