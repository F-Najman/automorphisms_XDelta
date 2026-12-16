import CheckGeneralTateSplitting
import CheckMarkedCorrespondence
import CheckMarkedCorrespondenceIteration
import CheckFourierClassification

/-! # The gonality branch of the modularity criterion

The argument only uses a single Frobenius lift. Each new automorphism
obtained by removing the output diamond is itself an automorphism of the
same analytic curve, so one can repeat the argument. No global bound on
the conductors of twists, identification of a marked moduli scheme, or
enumeration of descending isogenies is used here. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (M : ℕ) [NeZero M] (H : Subgroup (ZMod M)ˣ) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Γ" => gammaDelta M H
local notation "X" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar M H

local instance : CompactSpace X :=
  (gammaDelta M H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

section Realization

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k]
variable {I C : Type*} [Fintype I] [DecidableEq I] [Fintype C]
variable {V : I → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module k (V i)]
  [∀ i, FiniteDimensional k (V i)]

/-- The good-prime correspondence has a successor for every automorphism.
Only the number of characters in the complementary quotient is bounded. -/
theorem analyticHecke_step_of_small_character_quotient
    (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization M H p k κ I V C)
    (hsmall : Fintype.card C < Analytic.genus Γ - 1)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))
    (u : Analytic.Aut Γ) :
    ∃ w : Analytic.Aut Γ, ∀ P : X, pointDivisor M ℓ H hg (u P) =
      WeilDivisor.pushforward w (pointDivisor M ℓ H hg P) := by
  let ι : ℚbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨a, hu, _⟩ := existsUnique_arithmeticAutDescends M H ι (by omega) u
  obtain ⟨r, hr, hprime⟩ := Nat.exists_infinite_primes (ℓ + 1)
  let : Fact r.Prime := ⟨hprime⟩
  obtain ⟨A, s, hA, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  let x₀ : X := Subgroup.CompactifiedQuotient.ofCusp ((gammaDelta M H).cuspOrbitOfSL2Z 1)
  obtain ⟨v, _, hPic⟩ := markedAnalyticHeckePicard_at_frobenius M H p k ℓ r hg hs
    (by omega) κ ι x₀ R hsmall A hA s ht a u hu
  exact ⟨_, analyticHeckePointDivisor_twisted_of_markedPicard M H ℓ hg hs u v hPic hgon⟩

theorem modular_of_small_character_quotient
    (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
    (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
    (R : PrimitiveJacobianRealization M H p k κ I V C)
    (hsmall : Fintype.card C < Analytic.genus Γ - 1)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X)) :
    ∀ u : Analytic.Aut Γ, Analytic.IsModular u :=
  analyticAut_modular_of_twisted_identity M H ℓ hg hs
    (analyticHecke_step_of_small_character_quotient M H ℓ p k hg hs κ R hsmall hgon)

end Realization

section Packets

variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}
variable (P : (a : IntermediateTateEigencharacters M H S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)
local notation "ΓM" => gammaDelta M H
local notation "XM" => Analytic.Curve ΓM
local notation "IM" => IntermediateTateEigencharacters M H S p k

local instance : CompactSpace XM :=
  (gammaDelta M H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Arbitrary levels and diamond subgroups. No hypothesis about an
embedding of the non-CM part or a quotient of the Tate module remains. -/
theorem modular_of_few_selfTwists
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)
    (hsmall : 2 * Nat.card (SelfTwistCopies P) < Analytic.genus ΓM - 1)
    (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XM)) :
    ∀ u : Analytic.Aut ΓM, Analytic.IsModular u := by
  classical
  let κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  let : Finite IM := finite_intermediateTateEigencharacters
  let : Fintype IM := Fintype.ofFinite _
  let : ∀ i : StrongCopies P, FiniteDimensional k (StrongSpace P i) :=
    fun i => Module.finite_of_finrank_pos (show 0 < Module.finrank k (P i.val.1).Space by
      rw [(P i.val.1).finrank_space]; decide)
  obtain ⟨R, _, _⟩ := exists_primitiveJacobianRealization P hc hi κ
  refine modular_of_small_character_quotient M H ℓ p k hg hs κ R ?_ hgon
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, ← Nat.card_eq_fintype_card]
  exact hsmall

theorem fourier_modular_of_few_selfTwists
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)
    (hsmall : 2 * Nat.card (SelfTwistCopies P) < Analytic.genus ΓM - 1)
    (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XM))
    (ι : ℚbar →ₐ[ℚ] ℂ) :
    ∀ a : xHFunctionFieldBar M H ≃ₐ[ℚbar] xHFunctionFieldBar M H, IsFourierModular M H ι a :=
  (fourier_all_modular_iff M H ι (by omega)).mpr
    (modular_of_few_selfTwists ℓ P hc hi hsmall hg hs hgon)

end Packets

section Top

variable {M : ℕ} [NeZero M] {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
local notation "Kₚ" => PadicAlgCl p
local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "Γ₀" => gammaDelta M H₀

local instance : CompactSpace (Analytic.Curve Γ₀) :=
  (gammaDelta M H₀).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- For X₀ of arbitrary level, there are only two numerical inputs,
the number of copies admitting a quadratic self-twist and the gonality. -/
theorem top_modular_of_few_selfTwists
    (P : (a : IntermediateTateEigencharacters M H₀ S p Kₚ) →
      IntermediateTatePrimitivePacket (M := M) (H := H₀) (S := S) (p := p) (k := Kₚ) hS a)
    (hpM : ¬ p ∣ M) (hsmall : 2 * Nat.card (SelfTwistCopies P) < Analytic.genus Γ₀ - 1)
    (hg : ¬ ℓ ∣ M) (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction (Analytic.Curve Γ₀))) :
    ∀ u : Analytic.Aut Γ₀, Analytic.IsModular u :=
  modular_of_few_selfTwists ℓ P (continuous_padicInt_algebraMap_padicAlgCl p)
    (fun a => topPacket_irreducible (P a) hpM) hsmall hg (Subgroup.mem_top _) hgon

end Top

#print axioms analyticHecke_step_of_small_character_quotient
#print axioms modular_of_small_character_quotient
#print axioms modular_of_few_selfTwists
#print axioms fourier_modular_of_few_selfTwists
#print axioms top_modular_of_few_selfTwists

end
end Paper60.OggPort
