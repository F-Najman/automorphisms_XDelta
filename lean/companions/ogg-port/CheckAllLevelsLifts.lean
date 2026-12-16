import CheckAllLevelsCriterion

/-! # Cyclotomic descent and correspondence identities at every lift

These forms of the criteria assume conductor control between strong packets.
The trace routes retain the finite-intersection hypothesis, and part (b)
additionally uses compatible adjoints.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.Hecke Paper60.GonalityBridge IndependentWork.HeckeInclusion
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold TensorProduct Matrix Classical

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {M : ℕ} [NeZero M] {H : Subgroup (ZMod M)ˣ} {S : Set ℕ} {p : ℕ}
    [Fact p.Prime] {hS : S.Finite}
local notation "K" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters M H S p K
local notation "Γ" => gammaDelta M H
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Fa" => xHFunctionFieldBar M H
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH M H)
local notation "act" => intermediateJacobianAutTate M H p K
local notation "hc" => continuous_padicInt_algebraMap_padicAlgCl p
variable (P : (a : IntermediateTateEigencharacters M H S p (PadicAlgCl p)) → IntermediateTatePrimitivePacket
    (M := M) (H := H) (S := S) (p := p) (k := PadicAlgCl p) hS a)
variable (hp : ¬ p ∣ M)
local notation "small" => 2 * Nat.card (ClassicalSelfTwistCopies P) < Analytic.genus Γ - 1
local instance : Finite I := finite_intermediateTateEigencharacters
local instance : Fintype I := Fintype.ofFinite _
local instance allLiftsStrongFinite (i : StrongCopies P) : FiniteDimensional K (StrongSpace P i) :=
  Module.finite_of_finrank_pos (show 0 < Module.finrank K (P i.val.1).Space by
    rw [(P i.val.1).finrank_space]; decide)
local instance : CompactSpace X :=
  (gammaDelta M H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
variable (ι : ℚbar →ₐ[ℚ] ℂ) (τ : PadicAlgCl p →+* ℂ)
variable (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
local notation "T" => intermediateHeckeTate M H p K ⟨ℓ, Fact.out⟩
local notation "B" => act (arithmeticDiamond M H (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace K W
local notation "comparison" => FiniteHeckeIntersectionFormula M H p K ℓ hg ι

variable (hfactor : StrongTwistsFactor P κ)

include hp hfactor in
/-- Corollary 3.4 with classical self-twist counts. The remaining twist
condition refers to pairs of strong primitive constituents only. -/
theorem fourierAut_corollary34_allLevels (hsmall : small) (a : Ga) :
    FourierAutDescendsToCyclotomic M κ H a ∧
      (∀ s t : Gal, levelCyclotomicCharacter M κ s = levelCyclotomicCharacter M κ t →
        cyclotomicDiamondConj M H κ s a = cyclotomicDiamondConj M H κ t a) ∧
      (∀ (d : (ZMod M)ˣ) (s : Gal), levelCyclotomicCharacter M κ s = d ^ 2 →
        cyclotomicDiamondConj M H κ s a = arithmeticDiamond M H d * a *
          (arithmeticDiamond M H d)⁻¹) :=
  fourierAut_corollary34_of_packets P hc (fun a => (P a).irreducible hp) κ hfactor
    (by rwa [card_selfTwistCopies_allLevels P hp]) a

include hp hfactor τ in
/-- Part (a) for every lift, in the marked convention. -/
theorem proposition41a_allLevels (hne : ℓ ≠ p) (hsmall : small)
    (hint : comparison)
    {L : Type*} [Fintype L] (b : Module.Basis L ℂ (SH Γ)) (eigen : L → ℂ)
    (hb : ∀ i, heckeH (gamma1_le_gammaDelta M H) (gammaDelta_le_gamma0 M H) ℓ (b i) = eigen i • b i)
    (hbig : ((ℓ : ℝ) + 1)^2 < ∑ i, ‖eigen i‖ ^ 2)
    (σ : Gal) (hσ : levelCyclotomicCharacter M κ σ = primeDiamond hg)
    (u : Aut) (a : Ga) (hu : AnalyticAutDescends M H ι u a) :
    MarkedHeckeIdentity M H ℓ hg ι κ σ u a := by
  obtain ⟨R, _, _⟩ := exists_primitiveJacobianRealization P hc
    (fun a => (P a).irreducible hp) κ
  obtain ⟨A, s, hA, hf⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  have hc' : Fintype.card (SelfTwistCopies P × Fin 2) < Analytic.genus Γ - 1 := by
    rw [Fintype.card_prod, Fintype.card_fin, mul_comm, ← Nat.card_eq_fintype_card,
      card_selfTwistCopies_allLevels P hp]
    exact hsmall
  have he := (fourierAut_corollary34_allLevels P hp κ hfactor hsmall a).2.1 σ s
    (hσ.trans (levelCyclotomicCharacter_of_isFrobeniusAt M κ hg A hA s hf).symm)
  unfold MarkedHeckeIdentity
  rw [he]
  exact markedHeckeIdentity_of_sum_norm_sq M H p K ℓ hg ι τ κ R hne A hA s hf hc'
    hint b eigen hb hbig u a hu

include hp hfactor hs in
/-- Part (c) for every lift. This route needs no intersection formula. -/
theorem proposition41c_allLevels (hsmall : small)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))
    (σ : Gal) (hσ : levelCyclotomicCharacter M κ σ = primeDiamond hg) (u : Aut) :
    ∃ a : Ga, AnalyticAutDescends M H ι u a ∧ MarkedHeckeIdentity M H ℓ hg ι κ σ u a := by
  obtain ⟨a, v, hu, hv, he⟩ := proposition41c_of_packets P hc (fun a => (P a).irreducible hp)
    κ hfactor (by rwa [card_selfTwistCopies_allLevels P hp]) ℓ hg hs hgon ι σ hσ u
  exact ⟨a, hu, v, hv, he⟩

include hp hfactor in
/-- Part (b) for every lift. Conductor control enters the comparison of
the two conjugates on the strong subspace, without any genus inequality. -/
theorem proposition41b_allLevels (hne : ℓ ≠ p) (ho : ℓ ∉ S)
    (hint : comparison)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End K W →+* Matrix J J ℂ)
    (htr : ∀ G, (ρ G).trace = τ (tr G))
    (hT : (ρ B)ᴴ = ρ T) (hact : ∀ c : Ga, (ρ (act c))ᴴ = ρ (act c⁻¹))
    (hbig : ((ℓ : ℝ) + 1)^2 <
      (∑ i : StrongCopies P, ‖(τ (i.val.1.val (Sum.inl ⟨ℓ, Fact.out, hg, ho⟩)) : ℂ)‖ ^ 2) -
      (∑ i : SelfTwistCopies P, ‖(τ (i.val.1.val (Sum.inl ⟨ℓ, Fact.out, hg, ho⟩)) : ℂ)‖ ^ 2))
    (σ : Gal) (hσ : levelCyclotomicCharacter M κ σ = primeDiamond hg)
    (u : Aut) (a : Ga) (hu : AnalyticAutDescends M H ι u a) :
    MarkedHeckeIdentity M H ℓ hg ι κ σ u a := by
  have hi := fun a => (P a).irreducible hp
  obtain ⟨R, _, hrep, hR⟩ := exists_heckePrimitiveJacobianRealization P hc hi κ
  let U : NonCMJacobianRealization M H p K κ (StrongCopies P) (StrongSpace P)
      (SelfTwistCopies P × Fin 2) := ⟨R, by
    intro i j χ h
    rw [hrep i, hrep j] at h
    exact hfactor _ _ i.property j.property χ h⟩
  obtain ⟨E, hE, hfix⟩ := exists_projection_to_subspace (LinearMap.range R.embedding)
  refine markedHeckeIdentity_of_trace_difference M H p K ℓ hg ι τ κ R hne hint E hE hfix
    ρ htr hT hact ?_ σ hσ u a hu
    (inverseDiamondHecke_on_strong_range_of_lift M H p K ℓ hg κ hne U σ hσ a)
  rw [heckeNorm_trace_difference_eq_sum_norm_sq P ℓ hg ho τ hc hi R hR E hE hfix]
  exact mul_lt_mul_of_pos_left hbig (by norm_num)

#print axioms fourierAut_corollary34_allLevels
#print axioms proposition41a_allLevels
#print axioms proposition41b_allLevels
#print axioms proposition41c_allLevels

end
end Paper60.OggPort
