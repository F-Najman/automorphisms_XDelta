import S3Evaluate
import S3FixedDimensions

/-! The non-CM factor has all the strong coordinates, with old copies. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2200000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.SectionThree

open Paper60.OggPort Paper60.OggHecke Paper60.CMComparison
open AlgebraicCurve ModularCurve Paper60.SectionSeven
open scoped TensorProduct Classical
noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local notation "J" => JH N Δ
local notation "EndJ" => AddMonoid.End (JH N Δ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "Ev" => extendedAction Δ p K
local notation "act" => intermediateJacobianAutTate N Δ p K
local notation "D" => arithmeticDiamond N Δ
open Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2

local notation "Idx" => IntermediateTateEigencharacters N Δ ∅ p K
variable (P : (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) →
  IntermediateTatePrimitivePacket (M := N) (H := Δ) (S := ∅) (p := p) (k := PadicAlgCl p)
    Set.finite_empty a)
local notation "All" => (Σ a : Idx, Fin (P a).copies)
local notation "T" => intermediateGoodTateOperator N Δ ∅ p K
local notation "valAt" => MvPolynomial.eval₂Hom (Int.castRingHom K)

local instance : Finite Idx := finite_intermediateTateEigencharacters
local instance : Fintype Idx := Fintype.ofFinite _
local instance (i : StrongCopies P) : FiniteDimensional K (StrongSpace P i) :=
  Module.finite_of_finrank_pos (show 0 < Module.finrank K (P i.val.1).Space by
    rw [(P i.val.1).finrank_space]; decide)

variable (hp : ¬ p ∣ N) (τ : PadicAlgCl p ≃+* ℂ)
    (hP : ∀ (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j))
    (A : CMOperator Δ)


variable (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
local notation "Strong" => NonCMJacobianRealization N Δ p K κ
  (StrongCopies P) (StrongSpace P) (SelfTwistCopies P × Fin 2)

theorem rank_other (p : ℕ) [Fact p.Prime] :
    Module.finrank (PadicAlgCl p) (LinearMap.range
      (extendedAction Δ p (PadicAlgCl p) (complement A.scale A.op))) =
      2 * Module.finrank ℂ (nonCMSubspace Δ) := by
  let : Module.Finite ℤ_[p] (TateModule p (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).1
  let : Module.Free ℤ_[p] (TateModule p (JH N Δ)) :=
    (moduleFinite_and_free_padicInt_tateModule_jH N p Δ).2
  let : Module.Flat ℤ_[p] (PadicAlgCl p) := Module.Flat.trans ℤ_[p] ℚ_[p] _
  rw [extendedAction_apply, rank_baseChange]
  exact (image_rank p _ A.nonzero A.other_identity).symm.trans (A.other_rank p)

include hp hP in
theorem strong_card (B : Strong) (hs : Function.Surjective B.cmProjection) :
    Nat.card (StrongCopies P) = Module.finrank ℂ (nonCMSubspace Δ) := by
  have hc : Fintype.card (SelfTwistCopies P × Fin 2) =
      2 * Module.finrank ℂ (cmSubspaceDelta N Δ) := by
    rw [Fintype.card_prod, Fintype.card_fin, ← Nat.card_eq_fintype_card,
      card_selfTwistCopies_eq_cm P hp τ hP, mul_comm]
  rw [Nat.card_eq_fintype_card,
    card_nonCM_copies_of_cmProjection_surjective N Δ p K κ B hs hc,
    ← Paper60.Fixed.dimension_sum Δ, Nat.add_sub_cancel_left]

include hp hP in
/-- The non-CM Tate space in Proposition 3.2 is exactly the image of
the endomorphism whose scheme image is the complementary abelian variety. -/
theorem geometric_strong_range (hfactor : StrongTwistsFactor P κ) :
    ∃ B : Strong,
      LinearMap.range (Ev (complement A.scale A.op)) = LinearMap.range B.embedding := by
  obtain ⟨R,hs,he,hj⟩ := exists_heckePrimitiveJacobianRealization P
    (continuous_padicInt_algebraMap_padicAlgCl p) (fun a => (P a).irreducible hp) κ
  let B : Strong := ⟨R, by
    intro i j χ h
    rw [he i, he j] at h
    exact hfactor _ _ i.property j.property χ h⟩
  refine ⟨B, range_of_values A (fun i : StrongCopies P => i.val.1.val)
    B.embedding B.embedding_injective hj B.dimension_two ?_ ?_⟩
  · intro i
    exact (nonCM_value P hp τ hP A i.val).trans (ite_eq_right i.property)
  · rw [rank_other, strong_card P hp τ hP κ B hs]

#print axioms geometric_strong_range

end
end Paper60.SectionThree

