import CheckNebentypusIrreducibility
import CheckClassicalGonality
import CheckGeneralDescent
import CheckFullNormStrong
import CheckWeightedTrace

/-! # The general tests in §§3–5 on the actual intermediate curves

Choose an auxiliary prime away from the level. The ordinary irreducibility,
Tate decomposition and strong-subspace projection are now internal. We
count classical quadratic self-twists, without an assertion about their
sign. The modularity tests use an actual Frobenius and need no conductor
bound on twists between distinct packets.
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
local instance allLevelsStrongFinite (i : StrongCopies P) : FiniteDimensional K (StrongSpace P i) :=
  Module.finite_of_finrank_pos (show 0 < Module.finrank K (P i.val.1).Space by
    rw [(P i.val.1).finrank_space]; decide)
local instance : CompactSpace X :=
  (gammaDelta M H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

include hp in
theorem card_selfTwistCopies_allLevels :
    Nat.card (SelfTwistCopies P) = Nat.card (ClassicalSelfTwistCopies P) :=
  card_selfTwistCopies_eq_classical P hc (fun a => (P a).irreducible hp)

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
variable (ι : ℚbar →ₐ[ℚ] ℂ) (τ : PadicAlgCl p →+* ℂ)
variable (κ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar)
local notation "T" => intermediateHeckeTate M H p K ⟨ℓ, Fact.out⟩
local notation "B" => act (arithmeticDiamond M H (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace K W
local notation "comparison" => FiniteHeckeIntersectionFormula M H p K ℓ hg ι

include hp hg hs in
/-- The gonality route to modularity, with no representation hypothesis. -/
theorem modular_of_gonality_allLevels (hsmall : small)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X)) :
    ∀ a : Ga, IsFourierModular M H ι a :=
  (fourier_all_modular_iff M H ι (by omega)).mpr
    (modular_of_few_classicalSelfTwists ℓ P hc (fun a => (P a).irreducible hp)
      hsmall hg hs hgon)

include hp hs τ in
/-- Part (a) and the §5 criterion. Every vector in the indicated basis
is counted, even when several vectors have identical eigenvalues. -/
theorem modular_of_norm_allLevels (hne : ℓ ≠ p) (hsmall : small)
    (hint : comparison)
    {L : Type*} [Fintype L] (b : Module.Basis L ℂ (SH Γ)) (eigen : L → ℂ)
    (hb : ∀ i, heckeH (gamma1_le_gammaDelta M H) (gammaDelta_le_gamma0 M H) ℓ (b i) = eigen i • b i)
    (hbig : ((ℓ : ℝ) + 1)^2 < ∑ i, ‖eigen i‖ ^ 2) :
    ∀ a : Ga, IsFourierModular M H ι a := by
  let κ₀ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  obtain ⟨R, _, _⟩ := exists_primitiveJacobianRealization P hc
    (fun a => (P a).irreducible hp) κ₀
  obtain ⟨A, s, hA, hf⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  apply (fourier_all_modular_iff M H ι (by omega)).mpr
  refine analyticAut_modular_of_tate_trace M H p K ℓ hg ι τ κ₀ R hne A hA s hf hs ?_ hint ?_
  · rw [Fintype.card_prod, Fintype.card_fin, mul_comm, ← Nat.card_eq_fintype_card,
      card_selfTwistCopies_allLevels P hp]
    exact hsmall
  rw [heckeNorm_trace_eq_sum_norm_sq M H p K ℓ hg τ b eigen hb]
  simp only [Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul,
    sub_zero, Complex.ofReal_re]
  linarith

include hp hs in
/-- Part (b) and the §5 criterion. The trace difference is a difference
of two actual sums of squared norms. There is no smallness assumption. -/
theorem modular_of_norm_difference_allLevels (hne : ℓ ≠ p) (ho : ℓ ∉ S)
    (hgen : 2 ≤ Analytic.genus Γ) (hint : comparison)
    {J : Type*} [Fintype J] [DecidableEq J] (ρ : Module.End K W →+* Matrix J J ℂ)
    (htr : ∀ G, (ρ G).trace = τ (tr G))
    (hT : (ρ B)ᴴ = ρ T) (hact : ∀ c : Ga, (ρ (act c))ᴴ = ρ (act c⁻¹))
    (hbig : ((ℓ : ℝ) + 1)^2 <
      (∑ i : StrongCopies P, ‖(τ (i.val.1.val (Sum.inl ⟨ℓ, Fact.out, hg, ho⟩)) : ℂ)‖ ^ 2) -
      (∑ i : SelfTwistCopies P, ‖(τ (i.val.1.val (Sum.inl ⟨ℓ, Fact.out, hg, ho⟩)) : ℂ)‖ ^ 2)) :
    ∀ a : Ga, IsFourierModular M H ι a := by
  let κ₀ : CyclotomicField M ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  have hi := fun a => (P a).irreducible hp
  obtain ⟨R, _, _, hR⟩ := exists_heckePrimitiveJacobianRealization P hc hi κ₀
  obtain ⟨E, hE, hfix⟩ := exists_projection_to_subspace (LinearMap.range R.embedding)
  obtain ⟨A, s, hA, hf⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  apply (fourier_all_modular_iff M H ι hgen).mpr
  apply analyticAut_modular_of_invariant_tate_trace_difference M H p K ℓ hg ι τ κ₀ R hne A hA s hf
    hs hgen hint E hE hfix ρ htr hT hact
  rw [heckeNorm_trace_difference_eq_sum_norm_sq P ℓ hg ho τ hc hi R hR E hE hfix]
  exact mul_lt_mul_of_pos_left hbig (by norm_num)

#print axioms card_selfTwistCopies_allLevels
#print axioms modular_of_gonality_allLevels
#print axioms modular_of_norm_allLevels
#print axioms modular_of_norm_difference_allLevels

end
end Paper60.OggPort
