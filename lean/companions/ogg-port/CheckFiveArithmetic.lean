import CheckProposition91

/-! The numerical results and the existence direction of Theorem 1.1 on
the geometric Fourier fields. The reverse implication remains a separate
classification problem. -/

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace Paper60.OggPort

open ModularCurve AlgebraicCurve Paper60.Specialization

local notation "Qb" => AlgebraicClosure ℚ

variable (ι : Qb →ₐ[ℚ] ℂ)

/-- Genus and the three geometric automorphism counts. -/
def FourierCounts (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (genus total modular exceptional : ℕ) : Prop :=
  let X := xHFunctionFieldBar N Δ
  genusFF Qb X = genus ∧ Nat.card (X ≃ₐ[Qb] X) = total ∧
    Nat.card {a : X ≃ₐ[Qb] X // IsFourierModular N Δ ι a} = modular ∧
    Nat.card {a : X ≃ₐ[Qb] X // ¬ IsFourierModular N Δ ι a} = exceptional

/-- The arithmetic and analytic data agree, including for nonexceptional
rows whenever the analytic count has been certified. -/
theorem fourierCounts_of_analytic (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (g total modular exceptional : ℕ) (hg : 2 ≤ g)
    (hgen : Analytic.genus (gammaDelta N Δ) = g)
    (ht : Nat.card (Analytic.Aut (gammaDelta N Δ)) = total)
    (hm : Nat.card {u : Analytic.Aut (gammaDelta N Δ) // Analytic.IsModular u} = modular)
    (he : Nat.card {u : Analytic.Aut (gammaDelta N Δ) // ¬ Analytic.IsModular u} = exceptional) :
    FourierCounts ι N Δ g total modular exceptional := by
  have hh : 2 ≤ Analytic.genus (gammaDelta N Δ) := hgen.symm ▸ hg
  exact ⟨(genusFF_eq_analyticGenus N Δ).trans hgen,
    (card_fourierAut_eq_analytic N Δ hh).trans ht, (card_fourier_modular N Δ ι hh).trans hm,
    (card_fourier_nonmodular N Δ ι hh).trans he⟩

open Level63.Arithmetic in
theorem five_counts :
    FourierCounts ι 37 ⊤ 2 4 2 2 ∧
    FourierCounts ι 37 delta37 4 12 6 6 ∧
    FourierCounts ι 63 ⊤ 5 48 24 24 ∧
    FourierCounts ι 63 delta63 9 96 48 48 ∧
    FourierCounts ι 108 ⊤ 10 216 108 108 :=
  ⟨fourierCounts_of_analytic ι 37 ⊤ 2 4 2 2 (by decide)
      gammaDelta37_genus card_gamma0_37_aut gamma0_37_modularAut_count nonmodular_counts_37_108.1,
    fourierCounts_of_analytic ι 37 delta37 4 12 6 6 (by decide)
      genus_delta37 card_delta37_aut Level37.modular_count nonmodular_counts_37_108.2.1,
    ⟨genusY, card_Y, modular_Y ι, nonmodular_Y ι⟩,
    ⟨genusX, card_X, modular_X ι, nonmodular_X ι⟩,
    fourierCounts_of_analytic ι 108 ⊤ 10 216 108 108 (by decide)
      gammaDelta108_genus card_gamma0_108_aut gamma0_108_modularAut_count nonmodular_counts_37_108.2.2⟩

/-- On the arithmetic model, only exclusion outside the five pairs is
needed to finish the classification. -/
theorem fourierClassification_iff_exclusion :
    FourierClassification ι ↔
      ∀ (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ), -1 ∈ Δ →
        2 ≤ genusFF Qb (xHFunctionFieldBar N Δ) → ¬ IsExceptionalLevel N Δ →
          ∀ a, IsFourierModular N Δ ι a := by
  constructor
  · intro h N _ Δ hm hg hn a
    by_contra ha
    exact hn ((h N Δ hm hg).mp ⟨a, ha⟩)
  · intro h N _ Δ hm hg
    refine ⟨?_, fun he => (fourier_exceptional N Δ ι he).1⟩
    rintro ⟨a, ha⟩
    by_contra hn
    exact ha (h N Δ hm hg hn a)

theorem fourierTheorem11_iff :
    (FourierClassification ι ∧ FourierCounts ι 63 delta63 9 96 48 48) ↔ AnalyticTheorem11 := by
  rw [AnalyticTheorem11, fourierClassification_iff]
  exact and_congr Iff.rfl (iff_of_true (five_counts ι).2.2.2.1 Level63.analytic_level63Conclusion)

#print axioms fourierCounts_of_analytic
#print axioms five_counts
#print axioms fourierClassification_iff_exclusion
#print axioms fourierTheorem11_iff

end Paper60.OggPort
