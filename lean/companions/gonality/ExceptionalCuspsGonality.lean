import ExceptionalCusps
import Theorem11GeometricGonality

/-!
The finite agreement argument at `(N,D) = (630,5)`. The comparison assumptions
describe the realization of the primitive residue columns as cusps of the
smooth special fibre. The supersingular input is a disjoint family of points
fixed by the same Frobenius.
-/

open AlgebraicGeometry CategoryTheory Limits IsLocalRing
open TauCeti TauCeti.AlgebraicGeometry GonalityDensity GonalitySpecialization

namespace Paper60.ExceptionalCusps

universe u

variable {k K : Type u} [Field k] [Field K] [IsAlgClosed K] [Algebra k K]
  [CharP k 11] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]
  [SmoothOfRelativeDimension 1 f] [GeometricallyIntegral f]

local notation "g" => Spec.algebraMap k K
local notation "C" => pullback f g
local notation "c" => pullback.snd f g

local instance : Fact (Nat.Prime 11) := ⟨by decide⟩

abbrev PrimitiveColumn := {u : ZMod 630 × ZMod 630 // IsPrimitiveColumn u}

def cuspColumn (i : CuspLabel) : PrimitiveColumn := ⟨cuspRep i, cuspRep_primitive i⟩

def frobeniusColumn (x : PrimitiveColumn) : PrimitiveColumn :=
  ⟨(121 * x.val.1, x.val.2), by
    obtain ⟨a, b, h⟩ := x.property
    refine ⟨151 * a, b, ?_⟩
    change (151 * a) * (121 * x.val.1) + b * x.val.2 = 1
    calc
      _ = (151 * 121 : ZMod 630) * (a * x.val.1) + b * x.val.2 := by ring
      _ = 1 := by rw [show (151 * 121 : ZMod 630) = 1 by decide +kernel, one_mul, h]⟩

/-- The geometric input required from a cusp comparison at level 630. -/
structure CuspComparison (he : Nat.card k = 11 ^ 2) where
  center : PrimitiveColumn → (Spec (.of K) ⟶ C)
  section_isOver : ∀ i, center (cuspColumn i) ≫ c = 𝟙 _
  orbitInvariant : ∀ i, CuspBorelRel (cuspColumn i).val (frobeniusColumn (cuspColumn i)).val →
    center (cuspColumn i) = center (frobeniusColumn (cuspColumn i))
  orbitDetecting : ∀ i j, center (cuspColumn i) (closedPoint K) =
    center (cuspColumn j) (closedPoint K) → CuspBorelRel (cuspRep i) (cuspRep j)
  frobeniusEquivariant : ∀ i, center (frobeniusColumn (cuspColumn i)) =
    center (cuspColumn i) ≫ baseChangedFrobenius g 2 he f

/-- Together the two families give 2944 distinct agreement points. The existing
geometric Frobenius inequality therefore rules out degrees through 24. -/
theorem geometric_gonality_of_cusp_comparison (he : Nat.card k = 11 ^ 2)
    (comparison : CuspComparison f he)
    (ss : Fin 2880 → (Spec (.of K) ⟶ C))
    (hssOver : ∀ i, ss i ≫ c = 𝟙 _) (hssInj : Function.Injective (fun i => ss i (closedPoint K)))
    (hssAgree : ∀ i, ss i ≫ baseChangedFrobenius g 2 he f = ss i)
    (hdisjoint : ∀ i j, ss i (closedPoint K) ≠ comparison.center (cuspColumn j) (closedPoint K)) :
    25 ≤ fieldMorphismGonality c := by
  classical
  let x : Fin 2880 ⊕ CuspLabel → (Spec (.of K) ⟶ C) :=
    Sum.elim ss (comparison.center ∘ cuspColumn)
  have hx : ∀ i, x i ≫ c = 𝟙 _ := by
    intro i
    cases i with
    | inl a => exact hssOver a
    | inr a => exact comparison.section_isOver a
  have hdistinct : Function.Injective (fun i => x i (closedPoint K)) := by
    intro i j h
    cases i with
    | inl a =>
        cases j with
        | inl b => exact congrArg Sum.inl (hssInj h)
        | inr b => exact (hdisjoint a b h).elim
    | inr a =>
        cases j with
        | inl b => exact (hdisjoint b a h.symm).elim
        | inr b => exact congrArg Sum.inr (cuspRep_separated (comparison.orbitDetecting a b h))
  have hAgree : ∀ i, x i ≫ 𝟙 C = x i ≫ baseChangedFrobenius g 2 he f := by
    intro i
    rw [Category.comp_id]
    cases i with
    | inl a => exact (hssAgree a).symm
    | inr a =>
        exact (comparison.orbitInvariant a (cuspRep_frobenius a)).trans
          (comparison.frobeniusEquivariant a)
  have h := Theorem11.geometric_agreement_gonality f 11 2 he (by decide)
    Finset.univ x hx (fun i _ j _ hij => fun h => hij (hdistinct h)) (𝟙 C)
    (Category.id_comp c) (fun i _ => hAgree i)
  rw [Finset.card_univ, Fintype.card_sum, Fintype.card_fin, card_labels] at h
  norm_num at h
  omega

#print axioms geometric_gonality_of_cusp_comparison

end Paper60.ExceptionalCusps
