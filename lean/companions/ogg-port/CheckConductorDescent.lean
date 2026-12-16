import CheckConductorFricke
import CheckConductorPackets
import CheckClassicalCMTrace

/-! # Lemma 3.1(b), Corollary 3.4 and Proposition 3.5

The primitive newform conductor bound supplies the cyclotomic kernel
inclusion. Choosing a common complex specialization and counting all old
copies gives descent under the CM inequality on the cusp space.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical TensorProduct Matrix
open TauCeti.RiemannSurface Paper60.Hecke Paper60.GonalityBridge

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable {p : ℕ} [Fact p.Prime]
local notation "K" => PadicAlgCl p
local notation "I" => IntermediateTateEigencharacters N Δ ∅ p K
local notation "Packet" => IntermediateTatePrimitivePacket
  (M := N) (H := Δ) (S := ∅) (p := p) (k := K) Set.finite_empty
local notation "Γ" => gammaDelta N Δ
local notation "XΔ" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "D" => arithmeticDiamond N Δ

/-- Lemma 3.1(b). A common multiple of the two newform levels is
divisible by the conductor and its cyclotomic kernel kills the twist. -/
theorem primitiveTwist_conductor_and_kernel {L m : ℕ} [NeZero L] [NeZero m]
    (F : Newform L 2) (ψ : DirichletCharacter ℂ m)
    (hL : L ∣ N) (hT : F.primitiveTwistLevel ψ ∣ N)
    {k : Type} [Field k] (ι : ℂ →+* k)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (κm : CyclotomicField m ℚ →ₐ[ℚ] ℚbar) :
    ψ.conductor ∣ N ∧
      (levelCyclotomicCharacter N κ).ker ≤ (dirichletGaloisCharacter ψ ι κm).ker := by
  have hc := Conductor.conductor_dvd F ψ hL hT
  exact ⟨hc, levelCyclotomicCharacter_ker_le_of_dirichlet_conductor_dvd ι κ κm ψ hc⟩

/-- A common specialization simultaneously realizes all primitive packets
and gives conductor control for any cyclotomic embedding. -/
theorem exists_packets_strongTwistsFactor (τ : K ≃+* ℂ) :
    ∃ P : (a : I) → Packet a,
      (∀ a j, primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j)) ∧
      ∀ κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar, StrongTwistsFactor P κ := by
  obtain ⟨P, hP⟩ := exists_packets_common_embedding Δ τ
  exact ⟨P, hP, Conductor.strongTwistsFactor_of_primePowerBound Conductor.primePowerBound
    P (continuous_padicInt_algebraMap_padicAlgCl p) τ.toRingHom hP⟩

variable (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar)
variable (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ))

include hcm in
/-- Corollary 3.4 on the arithmetic Fourier field. The positive diamond
conjugation formula holds at every lift of a square. -/
theorem fourierAut_corollary34 (a : Ga) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s t : Gal, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ t →
        cyclotomicDiamondConj N Δ κ s a = cyclotomicDiamondConj N Δ κ t a) ∧
      ∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a = D d * a * (D d)⁻¹ := by
  obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (N + 1)
  let : Fact r.Prime := ⟨hpr⟩
  have hrN : ¬ r ∣ N := fun hd => (Nat.not_lt_of_ge (Nat.le_of_dvd (NeZero.pos N) hd)) hr
  obtain ⟨τ⟩ := TauCeti.Padic.nonempty_ringEquiv_complex r (PadicAlgCl r)
  obtain ⟨P, hP, hf⟩ := exists_packets_strongTwistsFactor Δ τ
  exact fourierAut_corollary34_classical P hrN τ hP κ (hf κ) hcm a

local instance : CompactSpace XΔ :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

variable (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
variable (ι : ℚbar →ₐ[ℚ] ℂ)

include hcm hs in
/-- Proposition 3.5 on the compact analytic Picard group for every lift
of the good prime, in the marked coordinates. -/
theorem markedAnalyticHeckePicard_proposition35
    (s : Gal) (hsℓ : levelCyclotomicCharacter N κ s = primeDiamond hg) (a : Ga) :
    ∃ u v : Analytic.Aut Γ, AnalyticAutDescends N Δ ι u a ∧
      AnalyticAutDescends N Δ ι v (cyclotomicDiamondConj N Δ κ s a) ∧
      let T := markedAnalyticHeckePicard N Δ ℓ hg (goodPrimeDiamondRepresentative N ℓ hg)
      T.comp (analyticBiholomorphPicZero u) = (analyticBiholomorphPicZero v).comp T := by
  obtain ⟨_, hgal, hd⟩ := fourierAut_corollary34 Δ κ hcm a
  obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (ℓ + 1)
  let : Fact r.Prime := ⟨hpr⟩
  obtain ⟨A, t, hA, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  have htℓ := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA t ht
  have ht₂ : levelCyclotomicCharacter N κ (t * t) = (primeDiamond hg) ^ 2 := by
    rw [map_mul, htℓ, pow_two]
  have hst := hgal s t (hsℓ.trans htℓ.symm)
  rw [hst]
  obtain ⟨u, hu⟩ := exists_analyticAutDescends N Δ ι a
  obtain ⟨v, hv⟩ := exists_analyticAutDescends N Δ ι (cyclotomicDiamondConj N Δ κ t a)
  let x₀ : XΔ := Subgroup.CompactifiedQuotient.ofCusp ((gammaDelta N Δ).cuspOrbitOfSL2Z 1)
  exact ⟨u, v, hu, hv, markedAnalyticHeckePicard_twisted_of_cyclotomicConj N Δ r ℓ
    hg hs (by omega) (goodPrimeDiamondRepresentative N ℓ hg)
    (goodPrimeDiamondRepresentative_label N ℓ hg) κ ι x₀ A hA t ht a u v hu hv (hd _ _ ht₂)⟩

include hcm hs in
/-- Proposition 3.5 on the compact analytic Picard group for every lift
of the good prime, in coefficient coordinates. -/
theorem analyticHeckePicard_proposition35
    (s : Gal) (hsℓ : levelCyclotomicCharacter N κ s = primeDiamond hg) (a : Ga) :
    ∃ u v : Analytic.Aut Γ, AnalyticAutDescends N Δ ι u a ∧
      AnalyticAutDescends N Δ ι v (arithmeticAutGaloisConj N Δ s a) ∧
      let T := picardAction N ℓ Δ hg
      T.comp (analyticBiholomorphPicZero u) = (analyticBiholomorphPicZero v).comp T := by
  obtain ⟨_, hgal, hd⟩ := fourierAut_corollary34 Δ κ hcm a
  obtain ⟨r, hr, hpr⟩ := Nat.exists_infinite_primes (ℓ + 1)
  let : Fact r.Prime := ⟨hpr⟩
  obtain ⟨A, t, hA, ht⟩ :=
    ValuationSubring.exists_liesOverPrime_isFrobeniusAt_ratAlgClosure ⟨ℓ, Fact.out⟩
  have htℓ := levelCyclotomicCharacter_of_isFrobeniusAt N κ hg A hA t ht
  have ht₂ : levelCyclotomicCharacter N κ (t * t) = (primeDiamond hg) ^ 2 := by
    rw [map_mul, htℓ, pow_two]
  have hst := hgal s t (hsℓ.trans htℓ.symm)
  rw [cyclotomicDiamondConj, cyclotomicDiamondConj, hsℓ, htℓ] at hst
  rw [mul_left_cancel (mul_right_cancel hst)]
  obtain ⟨u, hu⟩ := exists_analyticAutDescends N Δ ι a
  obtain ⟨v, hv⟩ := exists_analyticAutDescends N Δ ι (arithmeticAutGaloisConj N Δ t a)
  obtain ⟨w, hw⟩ := exists_analyticAutDescends N Δ ι (arithmeticAutGaloisConj N Δ t⁻¹ a)
  let x₀ : XΔ := Subgroup.CompactifiedQuotient.ofCusp ((gammaDelta N Δ).cuspOrbitOfSL2Z 1)
  exact ⟨u, v, hu, hv, analyticHeckePicard_twisted_of_cyclotomicConj N Δ r ℓ
    hg hs (by omega) (goodPrimeDiamondRepresentative N ℓ hg)
    (goodPrimeDiamondRepresentative_label N ℓ hg) κ ι x₀ A hA t ht a u v w hu hv hw (hd _ _ ht₂)⟩

#print axioms primitiveTwist_conductor_and_kernel
#print axioms exists_packets_strongTwistsFactor
#print axioms fourierAut_corollary34
#print axioms markedAnalyticHeckePicard_proposition35
#print axioms analyticHeckePicard_proposition35

end
end Paper60.OggPort
