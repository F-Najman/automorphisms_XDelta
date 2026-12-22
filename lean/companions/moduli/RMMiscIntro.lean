import MarkedTheorem11
import NormalizerDelta.HDeltaCases

/-! # Two assertions of the introduction

Manuscript `main.tex` (fd7834f):

* line 128: "[DLM26, Conjecture 1.1] … Theorem 1.1 proves this for the curves X_Δ(N), with the
  optimal bound g(X_Δ(N)) ≥ 11, as g(X₀(108)) = 10."
  → `genus_le_ten_of_exceptional`, `all_modular_of_genus_ge_11` (Fourier field and marked curves),
  `optimal_108` (genus 10 and a non-modular automorphism).
* line 112: "if 4 ∤ N, 9 ∤ N and, for every prime p with p² ∣ N, some element of Δ is not ±1
  modulo p, then apart from the curves of Theorem 1.1, #Aut(X_Δ(N)_Q̄) is [(ℤ/Nℤ)ˣ : Δ] times the
  number of Q ∥ N such that the Atkin–Lehner operator w_Q normalizes Γ_Δ(N)".
  → `intro_order_formula` (with `sIota`, i.e. `ι_Q(Δ) = Δ`, which is the normalization of
  `Γ_Δ(N)` by `w_Q`, `NormalizerLean.al_mem_normG_iff`); proved from Corollary 10.4
  (`Corollaries.corollary104`) and `hDelta_eq_hPart_iff'`.
-/

set_option autoImplicit false

namespace Paper60.RMMisc

open AlgebraicCurve ModularCurve Paper60.OggPort Paper60.Specialization NormalizerLean

local notation "Qbar" => AlgebraicClosure ℚ

/-- The five exceptional curves have genus at most `10`. -/
theorem genus_le_ten_of_exceptional {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    (he : IsExceptionalLevel N Δ) : Analytic.genus (gammaDelta N Δ) ≤ 10 := by
  rcases isExceptionalLevel_iff.mp he with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ |
    ⟨rfl, h⟩ <;> cases h
  · rw [gammaDelta37_genus]; decide
  · simp only [gammaDelta_top_eq, gamma0_63_genus]; decide
  · rw [gammaDelta108_genus]
  · rw [genus_delta37]; decide
  · rw [gammaDelta63_genus]; decide

/-- **Genus at least 11** (Fourier field): every automorphism is modular. -/
theorem all_modular_of_genus_ge_11 (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 11 ≤ genusFF Qbar (xHFunctionFieldBar N Δ)) :
    ∀ a : xHFunctionFieldBar N Δ ≃ₐ[Qbar] xHFunctionFieldBar N Δ, IsFourierModular N Δ ι a := by
  have hex : ¬ IsExceptionalLevel N Δ := fun he => by
    have := genus_le_ten_of_exceptional he
    rw [genusFF_eq_analyticGenus] at hg
    omega
  have h := ((Corollaries.arithmetic ι).1 N Δ hs (le_trans (by norm_num) hg)).not.mpr hex
  push_neg at h
  exact h

/-- **Genus at least 11** (marked rational curves). -/
theorem all_modular_of_genus_ge_11_marked (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N]
    (Δ : Subgroup (ZMod N)ˣ) {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hg : 11 ≤ genusFF Qbar (xHFunctionFieldBar N Δ)) (R : Arithmetic.RationalCurve N Δ κ) :
    ∀ u : SectionThree.CurveAut R, MarkedCurve.IsModular ι R u :=
  fun _ => all_modular_of_genus_ge_11 ι Δ hs hg _

/-- The bound `11` is optimal: `X₀(108)` has genus `10` and a non-modular automorphism. -/
theorem optimal_108 (ι : Qbar →ₐ[ℚ] ℂ) :
    genusFF Qbar (xHFunctionFieldBar 108 ⊤) = 10 ∧
      ∃ a : xHFunctionFieldBar 108 ⊤ ≃ₐ[Qbar] xHFunctionFieldBar 108 ⊤,
        ¬ IsFourierModular 108 ⊤ ι a := by
  refine ⟨(genusFF_eq_analyticGenus 108 ⊤).trans gammaDelta108_genus, ?_⟩
  exact (fourier_exceptional 108 ⊤ ι (isExceptionalLevel_iff.mpr (by simp))).1

/-- **The order formula of the introduction.** -/
theorem intro_order_formula (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hg : 2 ≤ genusFF Qbar (xHFunctionFieldBar N Δ))
    (hex : ¬ IsExceptionalLevel N Δ) (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N)
    (hp : ∀ p : ℕ, p.Prime → p ^ 2 ∣ N → ∃ d ∈ Δ, ¬ IsPmOneMod p d) :
    Nat.card (xHFunctionFieldBar N Δ ≃ₐ[Qbar] xHFunctionFieldBar N Δ) = Δ.index * sIota N Δ := by
  have hd : hDelta N Δ = hPart N := by
    rw [hDelta_eq_hPart_iff']
    rintro (⟨p, hpp, -, hpN, hall⟩ | ⟨h3, -⟩ | ⟨h2, -⟩)
    · obtain ⟨d, hd, hn⟩ := hp p hpp hpN
      exact hn (hall d hd)
    · exact h9 ((by norm_num : (9 : ℕ) ∣ 3 ^ 4).trans h3)
    · exact h4 ((by norm_num : (4 : ℕ) ∣ 2 ^ 8).trans h2)
  obtain ⟨-, hc, hs', -⟩ := Corollaries.corollary104 ι Δ hs hg hex hd
  rw [hc, hs' h4 h9]

/-- The order formula of the introduction on the marked rational curves. -/
theorem intro_order_formula_marked (ι : Qbar →ₐ[ℚ] ℂ) {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar} (R : Arithmetic.RationalCurve N Δ κ)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hg : 2 ≤ genusFF Qbar (xHFunctionFieldBar N Δ))
    (hex : ¬ IsExceptionalLevel N Δ) (h4 : ¬ 4 ∣ N) (h9 : ¬ 9 ∣ N)
    (hp : ∀ p : ℕ, p.Prime → p ^ 2 ∣ N → ∃ d ∈ Δ, ¬ IsPmOneMod p d) :
    Nat.card (SectionThree.CurveAut R) = Δ.index * sIota N Δ :=
  (MarkedCurve.card_aut R).trans (intro_order_formula ι Δ hs hg hex h4 h9 hp)

end Paper60.RMMisc

#print axioms Paper60.RMMisc.genus_le_ten_of_exceptional
#print axioms Paper60.RMMisc.all_modular_of_genus_ge_11
#print axioms Paper60.RMMisc.all_modular_of_genus_ge_11_marked
#print axioms Paper60.RMMisc.optimal_108
#print axioms Paper60.RMMisc.intro_order_formula
#print axioms Paper60.RMMisc.intro_order_formula_marked
