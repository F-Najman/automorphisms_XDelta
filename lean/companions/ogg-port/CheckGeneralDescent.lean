import CheckGeneralTateSplitting
import CheckGaloisHecke
import CheckMarkedCorrespondence

/-! # Descent for arbitrary levels and diamond subgroups

All hypotheses on representations refer to the primitive packets at
their own levels. Twists only need to be controlled between packets
without a quadratic self-twist. Each such pair occurs once in this
hypothesis even when the packets have many old copies. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2700000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold TensorProduct

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ} [Fact p.Prime]
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k] {hS : S.Finite}
variable (P : (a : IntermediateTateEigencharacters M H S p k) →
    IntermediateTatePrimitivePacket (M := M) (H := H) (S := S) (p := p) (k := k) hS a)
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "Γ" => gammaDelta M H
local notation "X" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar M H

/-- Precisely the cyclotomic factorization in Lemma 3.1(b) used for
descent. There is no condition on twists of the character quotient. -/
def StrongTwistsFactor (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar) : Prop :=
  ∀ (a b : I), ¬ (P a).HasQuadraticSelfTwist → ¬ (P b).HasQuadraticSelfTwist →
    ∀ χ : Gal →* kˣ,
      Nonempty (Representation.Equiv (V := (P a).Space) (W := (P b).Space)
        (scalarTwist (V := (P a).Space) (P a).rep χ) (P b).rep) →
      (levelCyclotomicCharacter M κ).ker ≤ χ.ker

variable (hc : Continuous (algebraMap ℤ_[p] k))
  (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)
  (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
  (hfactor : StrongTwistsFactor P κ)

include hc hi hfactor in
theorem exists_nonCMJacobianRealization_of_packets :
    ∃ R : NonCMJacobianRealization M H p k κ (StrongCopies P) (StrongSpace P)
        (SelfTwistCopies P × Fin 2),
      Function.Surjective R.cmProjection ∧
      ∀ i, R.representations i = (P i.val.1).rep := by
  obtain ⟨R, hsurj, he⟩ := exists_primitiveJacobianRealization P hc hi κ
  refine ⟨⟨R, ?_⟩, hsurj, he⟩
  intro i j χ h
  rw [he i, he j] at h
  exact hfactor _ _ i.property j.property χ h

local instance instFiniteEigen : Finite I := finite_intermediateTateEigencharacters
local instance instFintypeEigen : Fintype I := Fintype.ofFinite _

local instance strongFinite (i : StrongCopies P) : FiniteDimensional k (StrongSpace P i) :=
  Module.finite_of_finrank_pos (show 0 < Module.finrank k (P i.val.1).Space by
    rw [(P i.val.1).finrank_space]; decide)

include hc hi hfactor in
/-- Corollary 3.4 on the Fourier field, conditional only on ordinary
irreducibility, conductor control, and the numerical self-twist bound. -/
theorem fourierAut_corollary34_of_packets
    (hsmall : 2 * Nat.card (SelfTwistCopies P) < Analytic.genus Γ - 1)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    FourierAutDescendsToCyclotomic M κ H a ∧
      (∀ s t : Gal, levelCyclotomicCharacter M κ s = levelCyclotomicCharacter M κ t →
        cyclotomicDiamondConj M H κ s a = cyclotomicDiamondConj M H κ t a) ∧
      (∀ (d : (ZMod M)ˣ) (s : Gal), levelCyclotomicCharacter M κ s = d ^ 2 →
        cyclotomicDiamondConj M H κ s a = arithmeticDiamond M H d * a *
          (arithmeticDiamond M H d)⁻¹) := by
  classical
  obtain ⟨R, hsurj, _⟩ := exists_nonCMJacobianRealization_of_packets P hc hi κ hfactor
  refine fourierAut_corollary34_of_cmProjection M H p k κ IsAlgClosed.lift R hsurj ?_ hsmall a
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Nat.card_eq_fintype_card]

local instance : CompactSpace X :=
  (gammaDelta M H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

include hc hi hfactor in
/-- The weighted correspondence at every cyclotomic lift. -/
theorem proposition41c_of_packets
    (hsmall : 2 * Nat.card (SelfTwistCopies P) < Analytic.genus Γ - 1)
    (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))
    (ι : ℚbar →ₐ[ℚ] ℂ)
    (s : Gal) (hsℓ : levelCyclotomicCharacter M κ s = primeDiamond hg) (u : Analytic.Aut Γ) :
    ∃ (a : Fa ≃ₐ[ℚbar] Fa) (v : Analytic.Aut Γ), AnalyticAutDescends M H ι u a ∧
      AnalyticAutDescends M H ι v (cyclotomicDiamondConj M H κ s a) ∧
      ∀ Q : X, markedAnalyticHeckePointDivisor M H ℓ hg (u Q) =
        WeilDivisor.pushforward v (markedAnalyticHeckePointDivisor M H ℓ hg Q) := by
  classical
  obtain ⟨R, hsurj, _⟩ := exists_nonCMJacobianRealization_of_packets P hc hi κ hfactor
  refine markedAnalyticHeckePointDivisor_proposition41c_of_cmProjection M H ℓ p k hg hs
    κ ι R hsurj ?_ hsmall hgon s hsℓ u
  rw [Fintype.card_prod, Fintype.card_fin, mul_comm, Nat.card_eq_fintype_card]

#print axioms exists_nonCMJacobianRealization_of_packets
#print axioms fourierAut_corollary34_of_packets
#print axioms proposition41c_of_packets

end
end Paper60.OggPort
