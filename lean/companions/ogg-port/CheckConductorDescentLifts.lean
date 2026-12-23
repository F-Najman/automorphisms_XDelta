import CheckConductorDescent

/-! # Proposition 4.1 at every prescribed cyclotomic lift

All three arguments use the actual classical forms and count old copies.
The trace arguments in (a) and (b) keep the finite intersection formula
explicit. Part (b) also uses a common matrix realization of the adjoints.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical TensorProduct Matrix
open TauCeti.RiemannSurface Paper60.Hecke Paper60.GonalityBridge TauCeti.AlgebraicGeometry

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable {p : ℕ} [Fact p.Prime] (hp : ¬ p ∣ N)
local notation "K" => PadicAlgCl p
local notation "Γ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "act" => intermediateJacobianAutTate N Δ p K

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
variable (ι : ℚbar →ₐ[ℚ] ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
variable (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ))
local notation "T" => intermediateHeckeTate N Δ p K ⟨ℓ, Fact.out⟩
local notation "B" => act (arithmeticDiamond N Δ (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace K W

include hp hcm in
/-- Part (a), given the finite intersection formula, with one term per
basis vector in the sum of squared norms. -/
theorem proposition41a_of_intersection (hne : ℓ ≠ p)
    (hint : FiniteHeckeIntersectionFormula N Δ p K ℓ hg ι)
    {L : Type*} [Fintype L] (b : Module.Basis L ℂ (SH Γ)) (eigen : L → ℂ)
    (hb : ∀ i, heckeH (gamma1_le_gammaDelta N Δ) (gammaDelta_le_gamma0 N Δ) ℓ (b i) = eigen i • b i)
    (hbig : ((ℓ : ℝ) + 1)^2 < ∑ i, ‖eigen i‖ ^ 2)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex p (PadicAlgCl p)
  obtain ⟨P, hP, hf⟩ := exists_packets_strongTwistsFactor Δ τ
  refine proposition41a_allLevels P hp ℓ hg ι τ.toRingHom κ (hf κ) hne ?_
    hint b eigen hb hbig σ hσ u a hu
  rw [← card_selfTwistCopies_allLevels P hp, card_selfTwistCopies_eq_cm P hp τ hP]
  omega

include hp in
/-- Part (b), given the finite intersection formula and compatible adjoints.
The inequality only involves the two classical sums. -/
theorem proposition41b_of_intersection (τ : K ≃+* ℂ) (hne : ℓ ≠ p)
    (hint : FiniteHeckeIntersectionFormula N Δ p K ℓ hg ι)
    {L : Type*} [Fintype L] [DecidableEq L] (ρ : Module.End K W →+* Matrix L L ℂ)
    (htr : ∀ G, (ρ G).trace = τ (tr G))
    (hT : (ρ B)ᴴ = ρ T) (hact : ∀ c : Ga, (ρ (act c))ᴴ = ρ (act c⁻¹))
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨P, hP, hf⟩ := exists_packets_strongTwistsFactor Δ τ
  exact proposition41b_classical P hp ℓ hg τ hP ι κ (hf κ) hne hint ρ htr hT hact
    hbig σ hσ u a hu

include hcm in
/-- Part (c) for each arithmetic Fourier automorphism and each lift. -/
theorem proposition41c (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XΔ))
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨u', v, hu', hv, hPic⟩ :=
    markedAnalyticHeckePicard_proposition35 Δ κ hcm ℓ hg hs ι σ hσ a
  have he := analyticAut_eq_of_common_descent N Δ ι hu' hu
  subst u'
  exact ⟨v, hv, markedAnalyticHeckePointDivisor_twisted_of_picard N Δ ℓ hg hs u v hPic hgon⟩

include hcm in
/-- Part (c) starting from any compact analytic automorphism. -/
theorem proposition41c_analytic (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction XΔ))
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (u : Analytic.Aut Γ) :
    ∃ a : Ga, AnalyticAutDescends N Δ ι u a ∧ MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨a, hu, _⟩ := existsUnique_arithmeticAutDescends N Δ ι (by omega) u
  exact ⟨a, hu, proposition41c Δ ℓ hg ι κ hcm hs hgon σ hσ u a hu⟩

#print axioms proposition41a_of_intersection
#print axioms proposition41b_of_intersection
#print axioms proposition41c
#print axioms proposition41c_analytic

end
end Paper60.OggPort
