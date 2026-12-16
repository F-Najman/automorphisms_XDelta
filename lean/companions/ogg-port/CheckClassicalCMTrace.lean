import CheckPacketCMBasis
import CheckAllLevelsLifts

/-! # The classical CM and non-CM sums in Proposition 4.1(b)

The sums use the original Fourier coefficients of the primitive forms
including lower levels, one term per degeneracy divisor. The modularity
test needs neither a smallness assumption nor conductor control.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.SectionSeven Paper60.CMBridgeWork.DimensionBridge
open IndependentWork.HeckeInclusion
open CongruenceSubgroup ModularFormClass TauCeti HeckeRing.GL2
open scoped Classical TensorProduct Matrix
open TauCeti.RiemannSurface Paper60.Hecke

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

local instance : Fintype (compatibleCMIndices Δ) := Fintype.ofFinite _
local instance : Fintype (compatibleNonCMIndices Δ) := Fintype.ofFinite _

/-- Each CM oldform contributes the coefficient of its primitive newform. -/
def classicalCMNorm (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) : ℝ :=
  ∑ v : compatibleCMIndices Δ, ‖qCoeff v.val.2.toCuspForm ℓ‖ ^ 2

/-- The complementary sum on precisely the non-CM indices. -/
def classicalNonCMNorm (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) : ℝ :=
  ∑ v : compatibleNonCMIndices Δ, ‖qCoeff v.val.val.2.toCuspForm ℓ‖ ^ 2

variable (hp : ¬ p ∣ N) (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)
    (τ : PadicAlgCl p ≃+* ℂ)
    (hτ : ∀ (a : IntermediateTateEigencharacters N Δ ∅ p (PadicAlgCl p)) (j : GoodHeckeGen N ∅),
      primitivePacket N ∅ (P a).level_dvd (P a).nebentypus (P a).form j = τ (a.val j))
    (hr : ExcludeRealTwists Δ)
local notation "t" => (Sum.inl ⟨ℓ, Fact.out, hg, Set.notMem_empty _⟩ : GoodHeckeGen N ∅)

include hp hτ hr in
theorem classicalNorms_eq_packetNorms :
    (∑ i : StrongCopies P, ‖τ (i.val.1.val t)‖ ^ 2) = classicalNonCMNorm Δ ℓ ∧
    (∑ i : SelfTwistCopies P, ‖τ (i.val.1.val t)‖ ^ 2) = classicalCMNorm Δ ℓ := by
  obtain ⟨⟨ec, hc⟩, ⟨en, hn⟩⟩ := exists_strong_and_cm_equivs P hp τ hτ hr
  constructor
  · unfold classicalNonCMNorm
    apply Fintype.sum_equiv en
    intro i
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hn i t).symm
  · unfold classicalCMNorm
    apply Fintype.sum_equiv ec
    intro i
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hc i t).symm

local notation "Γ" => gammaDelta N Δ
local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "W" => K ⊗[ℤ_[p]] TateModule p (JH N Δ)
local notation "act" => intermediateJacobianAutTate N Δ p K
local notation "T" => intermediateHeckeTate N Δ p K ⟨ℓ, Fact.out⟩
local notation "B" => act (arithmeticDiamond N Δ (primeDiamond hg)) * T
local notation "tr" => LinearMap.trace K W

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (ι : AlgebraicClosure ℚ →ₐ[ℚ] ℂ)
    (κ : CyclotomicField N ℚ →ₐ[ℚ] AlgebraicClosure ℚ)

include hp hr hs in
/-- The test from part (b), in terms of just the two classical sums.
Only the geometric comparison and adjoint hypotheses remain in addition
to excluding real twists and checking the numerical inequality. -/
theorem modular_of_classical_norm_difference (hne : ℓ ≠ p)
    (hgen : 2 ≤ Analytic.genus Γ) (hint : FiniteHeckeIntersectionFormula N Δ p K ℓ hg ι)
    {L : Type*} [Fintype L] [DecidableEq L] (ρ : Module.End K W →+* Matrix L L ℂ)
    (htr : ∀ G, (ρ G).trace = τ (tr G))
    (hT : (ρ B)ᴴ = ρ T) (hact : ∀ c : Ga, (ρ (act c))ᴴ = ρ (act c⁻¹))
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ) :
    ∀ a : Ga, IsFourierModular N Δ ι a := by
  obtain ⟨Q, hQ⟩ := exists_packets_common_embedding Δ τ
  obtain ⟨hn, hc⟩ := classicalNorms_eq_packetNorms Q hp ℓ hg τ hQ hr
  rw [← hn, ← hc] at hbig
  exact modular_of_norm_difference_allLevels Q hp ℓ hg hs ι τ.toRingHom hne (Set.notMem_empty _)
    hgen hint ρ htr hT hact hbig

include hp hτ hr in
/-- Corollary 3.4 with the numerical CM inequality on the actual cusp
space. Conductor control concerns only the chosen strong constituents. -/
theorem fourierAut_corollary34_classical (hfactor : StrongTwistsFactor P κ)
    (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus Γ)
    (a : Ga) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
      (∀ s s' : Gal, levelCyclotomicCharacter N κ s = levelCyclotomicCharacter N κ s' →
        cyclotomicDiamondConj N Δ κ s a = cyclotomicDiamondConj N Δ κ s' a) ∧
      (∀ (d : (ZMod N)ˣ) (s : Gal), levelCyclotomicCharacter N κ s = d ^ 2 →
        cyclotomicDiamondConj N Δ κ s a = arithmeticDiamond N Δ d * a *
          (arithmeticDiamond N Δ d)⁻¹) := by
  refine fourierAut_corollary34_allLevels P hp κ hfactor ?_ a
  rw [← card_selfTwistCopies_allLevels P hp, card_selfTwistCopies_eq_cm P hp τ hτ hr]
  omega

include hp hτ hr in
/-- The marked identity in (b) for every lift, from the difference of the
classical sums. The conductor assumption controls the prescribed lift. -/
theorem proposition41b_classical (hfactor : StrongTwistsFactor P κ)
    (hne : ℓ ≠ p) (hint : FiniteHeckeIntersectionFormula N Δ p K ℓ hg ι)
    {L : Type*} [Fintype L] [DecidableEq L] (ρ : Module.End K W →+* Matrix L L ℂ)
    (htr : ∀ G, (ρ G).trace = τ (tr G))
    (hT : (ρ B)ᴴ = ρ T) (hact : ∀ c : Ga, (ρ (act c))ᴴ = ρ (act c⁻¹))
    (hbig : ((ℓ : ℝ) + 1)^2 < classicalNonCMNorm Δ ℓ - classicalCMNorm Δ ℓ)
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg)
    (u : Analytic.Aut Γ) (a : Ga) (hu : AnalyticAutDescends N Δ ι u a) :
    MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  obtain ⟨hn, hc⟩ := classicalNorms_eq_packetNorms P hp ℓ hg τ hτ hr
  rw [← hn, ← hc] at hbig
  exact proposition41b_allLevels P hp ℓ hg ι τ.toRingHom κ hfactor hne (Set.notMem_empty _)
    hint ρ htr hT hact hbig σ hσ u a hu

#print axioms fourierAut_corollary34_classical
#print axioms proposition41b_classical
#print axioms classicalNorms_eq_packetNorms
#print axioms modular_of_classical_norm_difference

end
end Paper60.OggPort
