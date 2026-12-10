import NormalizerDelta.SigmaHCount
import NormalizerDelta.StatementsStar
import Paper60.MainStatement
import Paper60.ProjectiveComparison

/-!
# The order of the analytic modular automorphism group

The real special linear index in Theorem 10.6 gives the number of modular
biholomorphisms of the compactified modular curve. The nonexceptional formula
for all biholomorphisms follows from the complex-analytic classification.
-/

namespace Paper60

open scoped MatrixGroups

/-- The project and the normalizer library use the same subgroup of `SL₂(ℤ)`. -/
theorem gammaDelta_eq_normalizerLean (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    gammaDelta N Δ = NormalizerLean.GammaDelta N Δ := by
  ext g
  exact mem_gammaDelta_iff

/-- The real image used to define modular automorphisms is the one in the normalizer library. -/
theorem gammaDeltaReal_eq_normalizerLean (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    gammaDeltaReal N Δ = NormalizerLean.GammaDeltaR N Δ := by
  unfold gammaDeltaReal NormalizerLean.GammaDeltaR NormalizerLean.toR
  rw [gammaDelta_eq_normalizerLean]

namespace Analytic

/-- The modular biholomorphisms form a finite set at every positive level. -/
theorem finite_modularAut (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    Finite {u : Aut (gammaDelta N Δ) // IsModular u} := by
  let : Finite (SLNormalizerQuotient N Δ) := by
    change Finite (NormalizerLean.BG (gammaDeltaReal N Δ))
    rw [gammaDeltaReal_eq_normalizerLean]
    exact NormalizerLean.finite_BG_GammaDeltaR' N Δ
  let e := (slNormalizerQuotientEquiv N Δ hΔ).toEquiv.trans (modularAutEquiv (gammaDelta N Δ))
  exact Finite.of_surjective e e.surjective

/-- Theorem 10.6 on modular biholomorphisms of the compactified complex curve.
Here `nStar` is the adjusted level and `wStar` counts the exact divisors whose
Atkin–Lehner involution preserves the reduced subgroup. -/
theorem card_modularAut_formula (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (Nat.card {u : Aut (gammaDelta N Δ) // IsModular u} : ℚ) =
      Δ.index * (NormalizerLean.psi N / NormalizerLean.psi (NormalizerLean.nStar N Δ)) *
        NormalizerLean.wStar N Δ := by
  rw [card_modularAut_eq_real_normalizer_relIndex N Δ hΔ, gammaDeltaReal_eq_normalizerLean]
  exact NormalizerLean.card_BG_GammaDeltaR_hStar N Δ

/-- The order formula for all biholomorphisms in genus at least two at a
nonexceptional pair, conditional on the analytic form of Theorem 1.1. -/
theorem card_aut_formula_of_analyticClassification (classification : AnalyticClassification)
    (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ genus (gammaDelta N Δ)) (hex : ¬ IsExceptionalLevel N Δ) :
    (Nat.card (Aut (gammaDelta N Δ)) : ℚ) =
      Δ.index * (NormalizerLean.psi N / NormalizerLean.psi (NormalizerLean.nStar N Δ)) *
        NormalizerLean.wStar N Δ := by
  have hall (u : Aut (gammaDelta N Δ)) : IsModular u := by
    by_contra hu
    exact hex ((classification N Δ hΔ hg).mp ⟨u, hu⟩)
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  exact card_modularAut_formula N Δ hΔ

end Analytic

end Paper60
