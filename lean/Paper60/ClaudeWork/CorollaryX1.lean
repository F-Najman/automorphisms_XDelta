import NormalizerDelta.Gamma1Count
import Paper60.NormalizerOrder

/-!
# Corollaries 1.2 and 1.3 on the compact analytic curves

Corollary 1.2 (`cor:X1`) of Hexagon 2611.00443v1: for `N ≥ 3`, `N ≠ 4`, the modular
automorphism group of `X₁(N) = X_{±1}(N)` has order `2^ω(N) φ(N)/2` (Kim–Koo, Lang), and,
when the genus is at least two, every automorphism is modular, conditionally on the
analytic form of Theorem 1.1. Corollary 1.3 (`cor:sqfree`) is the squarefree case of
Theorem 1.1, again conditional on the analytic classification.
-/

namespace Paper60.ClaudeWork.CorollaryX1

open Paper60 Paper60.Analytic

/-- **The modular automorphisms of `X₁(N)`.** For `N ≥ 3`, `N ≠ 4`, the compact analytic
curve `X_{±1}(N)` has exactly `2^ω(N) · φ(N)/2` modular biholomorphisms. -/
theorem card_modularAut_X1 (N : ℕ) [NeZero N] (h3 : 3 ≤ N) (h4 : N ≠ 4) :
    Nat.card {u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N)) // Analytic.IsModular u} =
      2 ^ N.primeFactors.card * (Nat.totient N / 2) := by
  refine (card_modularAut_eq_real_normalizer_relIndex N _ (Subgroup.mem_zpowers _)).trans ?_
  rw [gammaDeltaReal_eq_normalizerLean]
  exact NormalizerLean.card_BG_pmGamma1R' h3 h4

/-- The same count read off from the general formula of Theorem 10.5
(`card_modularAut_formula`): `h* = 1`, `n* = N`, every exact divisor is `ι*`-stable. -/
theorem hStar_nStar_pmOne (N : ℕ) [NeZero N] (h4 : N ≠ 4) :
    NormalizerLean.hStar N (NormalizerLean.pmOne N) = 1 ∧
      NormalizerLean.nStar N (NormalizerLean.pmOne N) = N := by
  have h := NormalizerLean.hStar_pmOne' h4
  refine ⟨h, ?_⟩
  simp [NormalizerLean.nStar, h]

/-- `{±1}` is never one of the exceptional subgroups of Theorem 1.1. -/
theorem not_isExceptionalLevel_pmOne (N : ℕ) [NeZero N] (h3 : 3 ≤ N) :
    ¬ IsExceptionalLevel N (NormalizerLean.pmOne N) := by
  have hidx := NormalizerLean.index_pmOne h3
  intro hex
  rcases isExceptionalLevel_iff.mp hex with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · rw [eq_of_heq h, Subgroup.index_top] at hidx
    have : Nat.totient 37 = 36 := by rw [Nat.totient_prime (by norm_num)]
    omega
  · rw [eq_of_heq h, Subgroup.index_top] at hidx
    have : Nat.totient 63 = 36 := by decide
    omega
  · rw [eq_of_heq h, Subgroup.index_top] at hidx
    have : Nat.totient 108 = 36 := by decide
    omega
  · rw [eq_of_heq h, delta37_index] at hidx
    have : Nat.totient 37 = 36 := by rw [Nat.totient_prime (by norm_num)]
    omega
  · rw [eq_of_heq h, delta63_index] at hidx
    have : Nat.totient 63 = 36 := by decide
    omega

/-- Corollary 1.2 at a single level, from the classification at that level only. -/
theorem corollary_1_2_of_level (N : ℕ) [NeZero N] (h3 : 3 ≤ N) (h4 : N ≠ 4)
    (hres : (∃ u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N)), ¬ Analytic.IsModular u) ↔
      IsExceptionalLevel N (NormalizerLean.pmOne N)) :
    (∀ u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N)), Analytic.IsModular u) ∧
      Nat.card (Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N))) =
        2 ^ N.primeFactors.card * (Nat.totient N / 2) := by
  have hall (u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N))) :
      Analytic.IsModular u := by
    by_contra hu
    exact not_isExceptionalLevel_pmOne N h3 (hres.mp ⟨u, hu⟩)
  refine ⟨hall, ?_⟩
  rw [← Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  exact card_modularAut_X1 N h3 h4

/-- **Corollary 1.2** on the compact analytic curve `X₁(N)`, conditional on the analytic
classification (Theorem 1.1): if `g(X₁(N)) ≥ 2`, every automorphism is modular, and the
automorphism group has order `2^ω(N) φ(N)/2`. -/
theorem corollary_1_2 (classification : Paper60.AnalyticClassification) (N : ℕ) [NeZero N]
    (h3 : 3 ≤ N) (h4 : N ≠ 4)
    (hg : 2 ≤ Analytic.genus (gammaDelta N (NormalizerLean.pmOne N))) :
    (∀ u : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N)), Analytic.IsModular u) ∧
      Nat.card (Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N))) =
        2 ^ N.primeFactors.card * (Nat.totient N / 2) :=
  corollary_1_2_of_level N h3 h4 (classification N _ (Subgroup.mem_zpowers _) hg)

/-- Under the analytic classification, a squarefree exceptional level is `37`. -/
theorem eq_37_of_isExceptionalLevel_of_squarefree {N : ℕ} (hsq : Squarefree N)
    {Δ : Subgroup (ZMod N)ˣ} (hex : IsExceptionalLevel N Δ) :
    N = 37 ∧ (HEq Δ (⊤ : Subgroup (ZMod 37)ˣ) ∨ HEq Δ delta37) := by
  have h63 : ¬ Squarefree 63 := fun h =>
    absurd (Nat.isUnit_iff.mp (h 3 (by norm_num))) (by norm_num)
  have h108 : ¬ Squarefree 108 := fun h =>
    absurd (Nat.isUnit_iff.mp (h 3 (by norm_num))) (by norm_num)
  rcases isExceptionalLevel_iff.mp hex with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
  · exact ⟨rfl, Or.inl h⟩
  · exact absurd hsq h63
  · exact absurd hsq h108
  · exact ⟨rfl, Or.inr h⟩
  · exact absurd hsq h63

/-- **Corollary 1.3** on the compact analytic curves, conditional on the analytic
classification (Theorem 1.1): for squarefree `N` and `g(X_Δ(N)) ≥ 2`, every automorphism of
`X_Δ(N)` is modular unless `N = 37` and `Δ = (ℤ/37)ˣ` or `Δ = Δ₃₇`. -/
theorem corollary_1_3 (classification : Paper60.AnalyticClassification) (N : ℕ) [NeZero N]
    (hsq : Squarefree N) (Δ : Subgroup (ZMod N)ˣ) (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (hnot : ¬ (N = 37 ∧ (HEq Δ (⊤ : Subgroup (ZMod 37)ˣ) ∨ HEq Δ delta37))) :
    ∀ u : Analytic.Aut (gammaDelta N Δ), Analytic.IsModular u := by
  intro u
  by_contra hu
  exact hnot (eq_37_of_isExceptionalLevel_of_squarefree hsq
    ((classification N Δ hΔ hg).mp ⟨u, hu⟩))

/-- The exclusion of `corollary_1_3` without `HEq`. -/
theorem corollary_1_3_hnot_iff (N : ℕ) (Δ : Subgroup (ZMod N)ˣ) :
    (N = 37 ∧ (HEq Δ (⊤ : Subgroup (ZMod 37)ˣ) ∨ HEq Δ delta37)) ↔
      ∃ h : N = 37, (h ▸ Δ) = ⊤ ∨ (h ▸ Δ) = delta37 := by
  constructor
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h.imp eq_of_heq eq_of_heq⟩
  · rintro ⟨rfl, h⟩
    exact ⟨rfl, h.imp heq_of_eq heq_of_eq⟩

/-- **Corollary 1.3** at level `37`, without `HEq`. -/
theorem corollary_1_3_at_37 (classification : Paper60.AnalyticClassification)
    (Δ : Subgroup (ZMod 37)ˣ) (hΔ : (-1 : (ZMod 37)ˣ) ∈ Δ)
    (hg : 2 ≤ Analytic.genus (gammaDelta 37 Δ)) (htop : Δ ≠ ⊤) (h37 : Δ ≠ delta37) :
    ∀ u : Analytic.Aut (gammaDelta 37 Δ), Analytic.IsModular u :=
  corollary_1_3 classification 37 (by norm_num : Nat.Prime 37).squarefree Δ hΔ hg fun ⟨_, h⟩ =>
    h.elim (fun h => htop (eq_of_heq h)) (fun h => h37 (eq_of_heq h))

end Paper60.ClaudeWork.CorollaryX1
