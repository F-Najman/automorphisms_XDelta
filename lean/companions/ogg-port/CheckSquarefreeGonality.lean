import CheckGeneralGonalityCriterion
import CheckTwoFormTwistSectionThree

/-! # The gonality branch of the §5 criterion for squarefree X₀

The only size assumption is on the gonality of the compact complex
curve. The conclusion covers all automorphisms, with no restriction
on their field of definition. -/

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Paper60.OggPort

open ModularCurve Paper60.OggHecke Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
local notation "Gal" => (ℚbar ≃ₐ[ℚ] ℚbar)
variable (N : ℕ) [NeZero N] (ℓ : ℕ) [Fact ℓ.Prime]
local notation "H₀" => (⊤ : Subgroup (ZMod N)ˣ)
local notation "Γ" => gammaDelta N H₀
local notation "X" => Analytic.Curve Γ
local notation "Fa" => xHFunctionFieldBar N H₀

local instance : CompactSpace X :=
  (gammaDelta N H₀).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- Riemann–Roch supplies the small-genus exclusion on exactly the
meromorphic function field occurring in the gonality test. -/
theorem two_le_genus_of_strict_gonality
    (H : Subgroup (ZMod N)ˣ)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N H)))) :
    2 ≤ Analytic.genus (gammaDelta N H) := by
  let Y := Analytic.Curve (gammaDelta N H)
  let : CompactSpace Y := (gammaDelta N H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : FiniteCWType Y := (gammaDelta N H).isCofinite_map_sl2zToPSL2R.finiteCWType_compactifiedQuotient
  let F := MeromorphicFunction Y
  have hf : IsFunctionField ℂ F := MeromorphicFunction.isFunctionField
  let : Infinite (Place ℂ F) := Place.infinite hf
  obtain ⟨P⟩ : Nonempty (Place ℂ F) := inferInstance
  have hone : TauCeti.Divisor.degree (WeilDivisor.ofPoint P) = 1 := by
    rw [TauCeti.Divisor.degree_ofPoint, P.degree_eq_one_of_isAlgClosed_of_isFunctionField hf]
    rfl
  have h := gonality_le_genus_add_one hf isIntegrallyClosedIn_of_isAlgClosed hone
  have hgen : TauCeti.genus ℂ F = Analytic.genus (gammaDelta N H) :=
    MeromorphicComparison.genus_meromorphicFunction_eq_analyticGenus.trans
      (analyticGenus_eq_genus («X» := Y))
  rw [hgen] at h
  change 2 * (ℓ + 1) < gonality ℂ F at hgon
  have := (Fact.out : ℓ.Prime).two_le
  omega

/-- Proposition 4.1(c) on squarefree X₀ for every lift of σ_ℓ, with
the marked diamond convention and the ramification-weighted divisor. -/
theorem squarefreeTop_proposition41c
    (hN : Squarefree N) (hg : ¬ ℓ ∣ N)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))
    (κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar) (ι : ℚbar →ₐ[ℚ] ℂ)
    (s : Gal) (hs : levelCyclotomicCharacter N κ s = primeDiamond hg)
    (a : Fa ≃ₐ[ℚbar] Fa) :
    ∃ u v : Analytic.Aut Γ, AnalyticAutDescends N H₀ ι u a ∧
      AnalyticAutDescends N H₀ ι v (cyclotomicDiamondConj N H₀ κ s a) ∧
      ∀ P : X, markedAnalyticHeckePointDivisor N H₀ ℓ hg (u P) =
        WeilDivisor.pushforward v (markedAnalyticHeckePointDivisor N H₀ ℓ hg P) := by
  have hgen := two_le_genus_of_strict_gonality N ℓ H₀ hgon
  obtain ⟨u, v, hu, hv, hPic⟩ := squarefreeTop_markedAnalyticHeckePicard_proposition35
    N hN hgen ℓ hg κ ι s hs a
  exact ⟨u, v, hu, hv, markedAnalyticHeckePointDivisor_twisted_of_picard N H₀ ℓ hg
    (Subgroup.mem_top _) u v hPic hgon⟩

theorem squarefreeTop_modular_of_gonality
    (hN : Squarefree N) (hg : ¬ ℓ ∣ N)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X)) :
    ∀ u : Analytic.Aut Γ, Analytic.IsModular u := by
  have hgen := two_le_genus_of_strict_gonality N ℓ H₀ hgon
  let κ : CyclotomicField N ℚ →ₐ[ℚ] ℚbar := IsAlgClosed.lift
  let ι : ℚbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨s, hs⟩ := levelCyclotomicCharacter_surjective N κ (primeDiamond hg)
  apply analyticAut_modular_of_twisted_identity N H₀ ℓ hg (Subgroup.mem_top _)
  intro u
  obtain ⟨a, hu, _⟩ := existsUnique_arithmeticAutDescends N H₀ ι hgen u
  obtain ⟨u', v, hu', _, hPic⟩ := squarefreeTop_markedAnalyticHeckePicard_proposition35
    N hN hgen ℓ hg κ ι s hs a
  rw [analyticAut_eq_of_common_descent N H₀ ι hu' hu] at hPic
  exact ⟨_, analyticHeckePointDivisor_twisted_of_markedPicard N H₀ ℓ hg
    (Subgroup.mem_top _) u v hPic hgon⟩

theorem squarefreeTop_fourier_modular_of_gonality
    (hN : Squarefree N) (hg : ¬ ℓ ∣ N)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X))
    (ι : ℚbar →ₐ[ℚ] ℂ) :
    ∀ a : Fa ≃ₐ[ℚbar] Fa, IsFourierModular N H₀ ι a :=
  (fourier_all_modular_iff N H₀ ι (two_le_genus_of_strict_gonality N ℓ H₀ hgon)).mpr
    (squarefreeTop_modular_of_gonality N ℓ hN hg hgon)

#print axioms two_le_genus_of_strict_gonality
#print axioms squarefreeTop_proposition41c
#print axioms squarefreeTop_modular_of_gonality
#print axioms squarefreeTop_fourier_modular_of_gonality

end
end Paper60.OggPort
