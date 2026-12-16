import SectionSevenAll
import CheckFiveArithmetic
import Paper60.IndependentWork.SmallGenus.Result

/-! # The order formula above 200 and the remaining finite exclusion

The large-level argument and the five positive cases reduce the project
statement of Theorem 1.1 to a bounded range. The exclusion input can be
given on the arithmetic Fourier fields for a single embedding.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort
open AlgebraicCurve ModularCurve Paper60.Specialization

noncomputable section

local notation "ℚbar" => AlgebraicClosure ℚ
variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "Ga" => (xHFunctionFieldBar N Δ ≃ₐ[ℚbar] xHFunctionFieldBar N Δ)

/-- The normalizer order is the full automorphism order above 200. -/
theorem analytic_order_above200 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    (Nat.card (Analytic.Aut (gammaDelta N Δ)) : ℚ) =
      Δ.index * (NormalizerLean.psi N / NormalizerLean.psi (NormalizerLean.nStar N Δ)) *
        NormalizerLean.wStar N Δ := by
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv (modular_above200_all Δ hs hn).1)]
  exact Analytic.card_modularAut_formula N Δ hs

theorem fourier_order_above200 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    (Nat.card Ga : ℚ) =
      Δ.index * (NormalizerLean.psi N / NormalizerLean.psi (NormalizerLean.nStar N Δ)) *
        NormalizerLean.wStar N Δ := by
  rw [card_fourierAut_eq_analytic N Δ (Scan.genus_ge_two Δ hs hn)]
  exact analytic_order_above200 Δ hs hn

/-- Only the negative direction in the small-level range remains. -/
def SmallExclusion (ι : ℚbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ), 13 ≤ n → n ≤ 200 → -1 ∈ H →
    2 ≤ genusFF ℚbar (xHFunctionFieldBar n H) → ¬ IsExceptionalLevel n H →
    ∀ a, IsFourierModular n H ι a

theorem theorem11_iff_small (ι : ℚbar →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ SmallExclusion ι := by
  rw [← fourierTheorem11_iff ι, fourierClassification_iff_exclusion]
  constructor
  · intro h n _ H _ _ hs hg he
    exact h.1 n H hs hg he
  · intro h
    refine ⟨?_, (five_counts ι).2.2.2.1⟩
    intro n _ H hs hg he
    rcases le_or_gt n 200 with hu | hl
    · have h13 : 13 ≤ n := by
        by_contra! hlow
        have := IndependentWork.SmallGenus.result n (by omega) H
        rw [genusFF_eq_analyticGenus] at hg
        omega
      exact h n H h13 hu hs hg he
    · exact (modular_above200_all H hs hl).2 ι

/-- It suffices to investigate the small pairs failing the full
good-prime test. The genus and exceptional-level filters are retained. -/
def ResidualExclusion (ι : ℚbar →ₐ[ℚ] ℂ) : Prop :=
  ∀ (n : ℕ) [NeZero n] (H : Subgroup (ZMod n)ˣ), 13 ≤ n → n ≤ 200 → -1 ∈ H →
    2 ≤ genusFF ℚbar (xHFunctionFieldBar n H) → ¬ IsExceptionalLevel n H →
    ¬ Scan.passesFull H → ∀ a, IsFourierModular n H ι a

theorem theorem11_iff_residual (ι : ℚbar →ₐ[ℚ] ℂ) :
    AnalyticTheorem11 ↔ ResidualExclusion ι := by
  rw [theorem11_iff_small ι]
  constructor
  · intro h n _ H hl hu hs hg he _
    exact h n H hl hu hs hg he
  · intro h n _ H hl hu hs hg he
    by_cases hpass : Scan.passesFull H
    · rw [genusFF_eq_analyticGenus] at hg
      exact (Scan.both_of_full H hs hg hpass).2 ι
    · exact h n H hl hu hs hg he hpass

#print axioms analytic_order_above200
#print axioms fourier_order_above200
#print axioms theorem11_iff_small
#print axioms theorem11_iff_residual

end
end Paper60.OggPort
