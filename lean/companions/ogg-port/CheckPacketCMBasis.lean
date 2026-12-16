import CheckPacketCMCount

/-! # Exact indexing of old copies on an intermediate curve

Count all compatible classical indices using linear independence on Γ₁.
The doubled period comparison then gives surjectivity from the arithmetic
packets without a new multiplicity-one argument.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 900000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical TensorProduct

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K
local notation "Packet" => IntermediateTatePrimitivePacket
  (M := N) (H := Δ) (S := ∅) (p := p) (k := K) Set.finite_empty


variable {Δ}
variable (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
  IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
    Set.finite_empty a)


local notation "J" => (Σ a : I, Fin (P a).copies)
local instance : Finite I := finite_intermediateTateEigencharacters
local instance : Fintype I := Fintype.ofFinite _

theorem card_all_copies (hp : ¬ p ∣ N) :
    Nat.card (J) = Module.finrank ℂ (SH (gammaDelta N Δ)) := by
  let C := CuspForm (CohCarrier.GammaH N Δ) 2
  obtain ⟨n, _, eC, eT, _, _⟩ := exists_integral_goodOperator_matrices N Δ ∅ p K
  obtain ⟨e, _, _⟩ := primitiveCoordinates_of_irreducible P
    (continuous_padicInt_algebraMap_padicAlgCl p) (fun a => (P a).irreducible hp)
  let : ∀ i : J, Module.Finite K (P i.1).Space := fun i =>
    Module.finite_of_finrank_pos (by rw [(P i.1).finrank_space]; decide)
  have hc := eC.finrank_eq
  have ht := e.finrank_eq.symm.trans eT.finrank_eq
  rw [Module.finrank_pi_fintype] at ht
  simp only [IntermediateTatePrimitivePacket.finrank_space, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, Module.finrank_pi] at ht
  have hfin : Module.Finite ℂ C := Module.Finite.equiv (DiamondCompare.identify N Δ).symm
  rw [Module.finrank_prod, Module.finrank_pi, (DiamondCompare.identify N Δ).finrank_eq] at hc
  rw [Nat.card_eq_fintype_card]
  omega

variable (hp : ¬ p ∣ N) (τ : PadicAlgCl p ≃+* ℂ)
  (hτ : ∀ (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) (j : GoodHeckeGen N ∅),
    primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j))

include hp hτ in
theorem exists_classicalIndex_equiv :
    ∃ e : J ≃ compatibleIndices Δ,
      (∀ i j, classicalIndexSystem (e i).val j = τ (i.1.val j)) ∧
      (∀ i, HasImaginaryTwist (P i.1).form ↔ (e i).val ∈ compatibleCMIndices Δ) := by
  obtain ⟨f, hi, he, hm⟩ := exists_classicalIndex_injection P τ hτ
  have hc : Nat.card (J) = Nat.card (compatibleIndices Δ) := by
    refine le_antisymm (Nat.card_le_card_of_injective f hi) ?_
    rw [card_all_copies P hp]
    exact card_compatibleIndices_le Δ
  exact ⟨Equiv.ofBijective f ((Nat.bijective_iff_injective_and_card f).mpr ⟨hi, hc⟩), he, hm⟩

private def flattenCM (Δ : Subgroup (ZMod N)ˣ) :
    {v : compatibleIndices Δ // v.val ∈ compatibleCMIndices Δ} ≃ compatibleCMIndices Δ :=
  Equiv.subtypeSubtypeEquivSubtype fun ⟨χ, hχ, _⟩ => ⟨χ, hχ⟩

include hp hτ in
/-- Exact, without any restriction on real quadratic twists. -/
theorem card_imaginaryTwistCopies_eq :
    Nat.card (ImaginaryTwistCopies P) = Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  obtain ⟨e, _, hm⟩ := exists_classicalIndex_equiv P hp τ hτ
  rw [← card_compatibleCMIndices_eq]
  exact Nat.card_congr ((Equiv.subtypeEquiv e hm).trans (flattenCM Δ))

abbrev compatibleNonCMIndices (Δ : Subgroup (ZMod N)ˣ) :=
  {v : compatibleIndices Δ // v.val ∉ compatibleCMIndices Δ}

include hp hτ in
/-- These equivalences preserve every good Hecke eigenvalue, with one
index for each old copy in both summands. -/
theorem exists_strong_and_cm_equivs (hr : ExcludeRealTwists Δ) :
    (∃ e : SelfTwistCopies P ≃ compatibleCMIndices Δ, ∀ i j,
      classicalIndexSystem (e i).val j = τ (i.val.1.val j)) ∧
    (∃ e : StrongCopies P ≃ compatibleNonCMIndices Δ, ∀ i j,
      classicalIndexSystem (e i).val.val j = τ (i.val.1.val j)) := by
  obtain ⟨e, he, hm⟩ := exists_classicalIndex_equiv P hp τ hτ
  have hh (i : J) : (P i.1).HasQuadraticSelfTwist ↔ (e i).val ∈ compatibleCMIndices Δ :=
    ((P i.1).hasQuadraticSelfTwist_iff_hasQuadraticDirichletSelfTwist
      (continuous_padicInt_algebraMap_padicAlgCl p) ((P i.1).irreducible hp)).trans
        ((imaginaryTwist_iff_classical P hr i.1).symm.trans (hm i))
  refine ⟨⟨(Equiv.subtypeEquiv e hh).trans (flattenCM Δ), fun i j => he i.val j⟩, ?_⟩
  exact ⟨Equiv.subtypeEquiv e (fun i => not_congr (hh i)), fun i j => he i.val j⟩

include hp hτ in
theorem card_selfTwistCopies_eq_cm (hr : ExcludeRealTwists Δ) :
    Nat.card (SelfTwistCopies P) = Module.finrank ℂ (cmSubspaceDelta N Δ) := by
  obtain ⟨⟨e, _⟩, _⟩ := exists_strong_and_cm_equivs P hp τ hτ hr
  exact (Nat.card_congr e).trans (card_compatibleCMIndices_eq Δ)

#print axioms card_all_copies
#print axioms exists_classicalIndex_equiv
#print axioms card_imaginaryTwistCopies_eq
#print axioms exists_strong_and_cm_equivs
#print axioms card_selfTwistCopies_eq_cm

end
end Paper60.OggPort
