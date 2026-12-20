import CorollaryX1Fourier
import CheckConductorDescent
import Paper60.ClaudeWork.Corollary105

/-! # The squarefree, cyclotomic and order corollaries on Fourier fields

The numbering follows the December 20 manuscript. The earlier analytic
version of the special order formula is named `corollary_10_5`.
-/

set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.Specialization Paper60.SectionSeven
open ClaudeWork.CorollaryX1 ClaudeWork.Corollary105 NormalizerLean
open scoped MatrixGroups

noncomputable section
local notation "Qb" => AlgebraicClosure ℚ
local notation "Fa" n:max d:max => xHFunctionFieldBar n d
local notation "Ga" n:max d:max => (Fa n d ≃ₐ[Qb] Fa n d)

variable (classification : AnalyticClassification) (ι : Qb →ₐ[ℚ] ℂ)
  {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

include classification in
/-- Corollary 1.3, both directions, for every embedding. -/
theorem corollary13_fourier (hsq : Squarefree N) (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qb (Fa N Δ)) :
    (∃ a : Ga N Δ, ¬ IsFourierModular N Δ ι a) ↔
      N = 37 ∧ (HEq Δ (⊤ : Subgroup (ZMod 37)ˣ) ∨ HEq Δ delta37) := by
  rw [(fourierClassification_iff ι).mpr classification N Δ hs hg]
  refine ⟨eq_37_of_isExceptionalLevel_of_squarefree hsq, ?_⟩
  rintro ⟨hn,ht | hd⟩
  · exact isExceptionalLevel_iff.mpr (.inl ⟨hn,ht⟩)
  · exact isExceptionalLevel_iff.mpr (.inr (.inr (.inr (.inl ⟨hn,hd⟩))))

/-- Corollary 3.4 in the cusp-space formulation of (CM). Every square
has a lift, and all its lifts give the prescribed diamond conjugation. -/
theorem corollary34_fourier (κ : CyclotomicField N ℚ →ₐ[ℚ] Qb)
    (hcm : 2 * Module.finrank ℂ (cmSubspaceDelta N Δ) < genusFF Qb (Fa N Δ) - 1)
    (a : Ga N Δ) :
    FourierAutDescendsToCyclotomic N κ Δ a ∧
    ∀ d : (ZMod N)ˣ,
      (∃ σ, levelCyclotomicCharacter N κ σ = d ^ 2) ∧
      ∀ σ, levelCyclotomicCharacter N κ σ = d ^ 2 →
        cyclotomicDiamondConj N Δ κ σ a =
          arithmeticDiamond N Δ d * a * (arithmeticDiamond N Δ d)⁻¹ := by
  rw [genusFF_eq_analyticGenus] at hcm
  have hc := fourierAut_corollary34 Δ κ (by omega) a
  exact ⟨hc.1, fun d => ⟨levelCyclotomicCharacter_surjective N κ (d ^ 2), hc.2.2 d⟩⟩

include classification in
/-- Corollary 10.4 in the current manuscript. This also gives descent
along the actual inclusion of function fields. -/
theorem corollary104_fourier (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qb (Fa N Δ)) (hex : ¬ IsExceptionalLevel N Δ)
    (hd : hDelta N Δ = hPart N) :
    NormG (GammaDeltaR N Δ) ≤ Norm0 N ∧
    Nat.card (Ga N Δ) = Δ.index * sDelta N Δ ∧
    (¬ 4 ∣ N → ¬ 9 ∣ N → sDelta N Δ = sIota N Δ) ∧
    ∀ a : Ga N Δ, ∃! b : Ga N ⊤, IsFourierModular N ⊤ ι b ∧
      ∀ f : Fa N ⊤, a (fourierForget N le_top f) = fourierForget N le_top (b f) := by
  rw [genusFF_eq_analyticGenus] at hg
  have hc := corollary_10_5 classification N Δ hs hg hex hd
  refine ⟨normG_GammaDeltaR_le_Norm0' Δ hd, (card_fourierAut_eq_analytic N Δ hg).trans hc.2,
    fun h4 h9 => sDelta_eq_sIota' Δ h4 h9, ?_⟩
  intro a
  obtain ⟨v,hv,hl⟩ := corollary_10_5_descends_modular classification N Δ hs hg hex hd
    (fourierAutEquiv N Δ ι hg a)
  exact fourier_descent_of_lift ι le_top hg a v hv hl

include classification in
/-- Corollary 10.6, the general nonexceptional order formula. -/
theorem corollary106_fourier (hs : -1 ∈ Δ)
    (hg : 2 ≤ genusFF Qb (Fa N Δ)) (hex : ¬ IsExceptionalLevel N Δ) :
    (Nat.card (Ga N Δ) : ℚ) =
      Δ.index * (psi N / psi (nStar N Δ)) * wStar N Δ := by
  rw [genusFF_eq_analyticGenus] at hg
  rw [card_fourierAut_eq_analytic N Δ hg]
  exact Analytic.card_aut_formula_of_analyticClassification classification N Δ hs hg hex

#print axioms corollary13_fourier
#print axioms corollary34_fourier
#print axioms corollary104_fourier
#print axioms corollary106_fourier

end
end Paper60.OggPort
