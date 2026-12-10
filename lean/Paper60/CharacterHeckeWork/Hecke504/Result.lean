import Paper60.CharacterHeckeWork.Hecke504.Source42
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity
import Paper60.CharacterHeckeWork.Hecke1440.MultiSource
import Paper60.CharacterHeckeWork.Hecke784.Source14

/-! # Stage Hecke504 (parent C09): `196 < Re tr(T₁₃² | S₂(Γ₀(504)))`

This is the strict trace test of Proposition 4.1(a) at the residual level `N = 504 = 2³·3²·7` with
`ℓ = 13`. It is stated on the **actual** space `S₂(Γ₀(504)) = SH (Gamma0 504)` with the actual
operator `HeckeInclusion.heckeGamma0 504 13`.

Proof: old forms from the level-42 form
`F42 = η(2τ)²η(3τ)²η(14τ)²η(21τ)²/(η(τ)η(6τ)η(7τ)η(42τ)) - η(τ)²η(6τ)²η(7τ)²η(42τ)²/(η(2τ)η(3τ)η(14τ)η(21τ))`.
* `T₁₃ F42 = 6 F42` (`Source42.T13_F42`, new here).
* `504/42 = 12` has `τ(12) = 6` divisors, so there are six images `F42(dτ)`, `d ∣ 12`.
* They are linearly independent, because their leading exponents `q^d` are strictly ordered
  (`Hecke720.linearIndependent_V`).
* They lie in the `6`-eigenspace of `T₁₃` on `S₂(Γ₀(504))`.
* The Petersson complement contributes `≥ 0`, since `T₁₃` is self-adjoint on `Γ₀`
  (`Hecke720.trace_sq_ge_of_eigen`).
* So the contribution is `36·6 = 216 > 196 = (13+1)²`.

In addition (partial lemma `result'`), the nine images `E14(dτ)`, `d ∣ 36`, of Hecke784's level-14
form `E14 = η(τ)η(2τ)η(7τ)η(14τ)` lie in the `(-4)`-eigenspace (`T13_E14`, new here). Eigenspaces
for `6 ≠ -4` are independent (`Hecke1440.trace_sq_ge_of_two_eigen`), so the total is
`≥ 216 + 144 = 360`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke504

open PowerSeries
open CongruenceSubgroup UpperHalfPlane
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke510 (coeff_hecke coeffLin coeffLin_apply)
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen trace_sq_ge_of_eigen)
open Paper60.CharacterHeckeWork.Hecke1440 (trace_sq_ge_of_two_eigen)
open Paper60.CharacterHeckeWork.Hecke784 (E14 E14_ne_zero coeff_E14 eq_of_coeff14 jet14)

noncomputable section

/-! ### Level 14 at `ℓ = 13` (reusing Hecke784's `E14`) -/

/-- The `T₁₃`-relation `a_{13n} + [13 ∣ n]·13·a_{n/13} = -4 aₙ` through the Sturm bound `4` of
`Γ₀(14)` (coefficients through `q⁵²`). -/
def HeckeListT13_14 (a : List ℤ) : Prop :=
  ∀ n : Fin 5, a.getD (13 * n) 0 + (if 13 ∣ (n : ℕ) then 13 * a.getD (n / 13) 0 else 0) =
    -4 * a.getD n 0

instance (a : List ℤ) : Decidable (HeckeListT13_14 a) := by
  unfold HeckeListT13_14; infer_instance

theorem hecke13_jet14 : HeckeListT13_14 jet14 := by decide +kernel

/-- **`T₁₃ E14 = -4 E14`** on the actual `S₂(Γ₀(14))`. -/
theorem T13_E14 : heckeGamma0 14 13 E14 = (-4 : ℂ) • E14 := by
  apply eq_of_coeff14
  intro n hn
  rw [← coeffLin_apply 14 n ((-4 : ℂ) • E14), map_smul, coeffLin_apply, smul_eq_mul,
    coeff_hecke (by norm_num) (by norm_num), coeff_E14 (n := 13 * n) (by omega),
    coeff_E14 (n := n) (by omega), coeff_E14 (n := n / 13) (by omega)]
  have hk := hecke13_jet14 ⟨n, by omega⟩
  simp only at hk
  split_ifs with h13
  · simp only [h13, ite_true] at hk
    exact_mod_cast hk
  · simp only [h13, ite_false] at hk
    exact_mod_cast hk

theorem T13_E14_real : heckeGamma0 14 13 E14 = (((-4 : ℝ)) : ℂ) • E14 := by
  rw [T13_E14]; norm_num

/-! ### Reusable lemmas (any level `N`) -/

/-- **Reusable level-42 bound at `ℓ = 13`.** For `42 ∣ N`, `13 ∤ N`:
`36 · τ(N/42) ≤ Re tr(T₁₃² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T13_sq_ge_of_42 (N : ℕ) [NeZero N] (h42 : 42 ∣ N) (h13 : ¬ 13 ∣ N) :
    36 * ((N / 42).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 13 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h13
  have h := trace_sq_ge_of_eigen h42 (p := 13) (by norm_num) hpN F42_ne_zero T13_F42_real
  norm_num at h
  exact h

/-- **Reusable strict test from source 42.** If `42 ∣ N`, `13 ∤ N` and `5 < τ(N/42)`
(decidable for concrete `N`), then `196 < Re tr(T₁₃² | S₂(Γ₀(N)))`. -/
theorem gamma0_T13_sq_gt_of_42 (N : ℕ) [NeZero N]
    (h : 42 ∣ N ∧ ¬ 13 ∣ N ∧ 5 < (N / 42).divisors.card) :
    196 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).re := by
  obtain ⟨h42, h13, hc⟩ := h
  have h1 := (gamma0_T13_sq_ge_of_42 N h42 h13).1
  have hc' : (6 : ℝ) ≤ ((N / 42).divisors.card : ℝ) := by exact_mod_cast hc
  linarith

/-- **Reusable level-14 bound at `ℓ = 13`.** For `14 ∣ N`, `13 ∤ N`:
`16 · τ(N/14) ≤ Re tr(T₁₃² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T13_sq_ge_of_14 (N : ℕ) [NeZero N] (h14 : 14 ∣ N) (h13 : ¬ 13 ∣ N) :
    16 * ((N / 14).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 13 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h13
  have h := trace_sq_ge_of_eigen h14 (p := 13) (by norm_num) hpN E14_ne_zero T13_E14_real
  norm_num at h
  exact h

/-- **Reusable two-source bound at `ℓ = 13` (sources 42 and 14).** For `42 ∣ N`, `13 ∤ N`:
`36 · τ(N/42) + 16 · τ(N/14) ≤ Re tr(T₁₃² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T13_sq_ge_of_42_14 (N : ℕ) [NeZero N] (h42 : 42 ∣ N) (h13 : ¬ 13 ∣ N) :
    36 * ((N / 42).divisors.card : ℝ) + 16 * ((N / 14).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 13 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h13
  have h14 : 14 ∣ N := (show (14 : ℕ) ∣ 42 by norm_num).trans h42
  have h := trace_sq_ge_of_two_eigen h42 h14 (p := 13) (by norm_num) hpN F42_ne_zero E14_ne_zero
    T13_F42_real T13_E14_real (by norm_num)
  norm_num at h
  exact h

/-! ### Level 504 -/

/-- `504 / 42 = 12` has the six divisors `1, 2, 3, 4, 6, 12`. -/
theorem card_divisors_504_42 : (504 / 42 : ℕ).divisors.card = 6 := by decide

/-- `504 / 14 = 36` has the nine divisors `1, 2, 3, 4, 6, 9, 12, 18, 36`. -/
theorem card_divisors_504_14 : (504 / 14 : ℕ).divisors.card = 9 := by decide

theorem dvd_42_504 : 42 ∣ 504 := ⟨12, by norm_num⟩
theorem dvd_14_504 : 14 ∣ 504 := ⟨36, by norm_num⟩
theorem not_thirteen_dvd_504 : ¬ 13 ∣ 504 := by decide

/-- Partial lemma: the `6`-eigenspace of `T₁₃` on `S₂(Γ₀(504))` has dimension `≥ 6`
(the images `F42(dτ)`, `d ∣ 12`). -/
theorem six_le_finrank_eigen504_six : 6 ≤ Module.finrank ℂ (eigenW 504 13 (6 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 504) dvd_42_504 (p := 13) (by norm_num) (by norm_num)
    F42_ne_zero T13_F42
  rw [card_divisors_504_42] at h
  simpa using h

/-- Partial lemma: the `(-4)`-eigenspace of `T₁₃` on `S₂(Γ₀(504))` has dimension `≥ 9`
(the images `E14(dτ)`, `d ∣ 36`). -/
theorem nine_le_finrank_eigen504_neg4 : 9 ≤ Module.finrank ℂ (eigenW 504 13 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 504) dvd_14_504 (p := 13) (by norm_num) (by norm_num)
    E14_ne_zero T13_E14
  rw [card_divisors_504_14] at h
  simpa using h

/-- Partial lemma (source 42 alone): `216 ≤ Re tr(T₁₃² | S₂(Γ₀(504)))`; already strict. -/
theorem source42_only :
    216 ≤ (LinearMap.trace ℂ (SH (Gamma0 504)) (heckeGamma0 504 13 ^ 2)).re := by
  have h := (gamma0_T13_sq_ge_of_42 504 dvd_42_504 not_thirteen_dvd_504).1
  rw [card_divisors_504_42] at h
  norm_num at h
  linarith

/-- Partial lemma (source 14 alone): `144 ≤ Re tr(T₁₃² | S₂(Γ₀(504)))` (not enough). -/
theorem source14_only :
    144 ≤ (LinearMap.trace ℂ (SH (Gamma0 504)) (heckeGamma0 504 13 ^ 2)).re := by
  have h := (gamma0_T13_sq_ge_of_14 504 dvd_14_504 not_thirteen_dvd_504).1
  rw [card_divisors_504_14] at h
  norm_num at h
  linarith

/-- Partial lemma: `360 ≤ Re tr(T₁₃² | S₂(Γ₀(504)))`, and the trace is real. -/
theorem result' :
    360 ≤ (LinearMap.trace ℂ (SH (Gamma0 504)) (heckeGamma0 504 13 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 504)) (heckeGamma0 504 13 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T13_sq_ge_of_42_14 504 dvd_42_504 not_thirteen_dvd_504
  rw [card_divisors_504_42, card_divisors_504_14] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke504).** `(13 + 1)² = 196 < Re tr(T₁₃² | S₂(Γ₀(504)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 504 13`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    196 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 504 13) ^ 2)).re := by
  have h := source42_only
  linarith

/-- **Corollary: every `X_Δ(504)`.** For every `Δ ≤ (ℤ/504)ˣ`, the paper's
`S₁₃ = tr(⟨13⟩⁻¹T₁₃² | S₂(Γ_Δ(504)))` satisfies `196 < Re S₁₃` and `Im S₁₃ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 504)ˣ) :
    196 < (LinearMap.trace ℂ (SDelta 504 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 504 Δ) (Paper60.gammaDelta_le_gamma0 504 Δ) 13
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 504 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 504 Δ) (Paper60.gammaDelta_le_gamma0 504 Δ) 13
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 504) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 504 Δ) (Paper60.gammaDelta_le_gamma0 504 Δ) (p := 13)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 196 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 504 13) ^ 2)).re := result

/-- Reuse check at 756 (stage Hecke756 owns its endpoint): `756/42 = 18`, `36·τ(18) = 216`. -/
example : 196 < (LinearMap.trace ℂ (SH (Gamma0 756)) (heckeGamma0 756 13 ^ 2)).re :=
  gamma0_T13_sq_gt_of_42 756 ⟨⟨18, by norm_num⟩, by decide, by decide⟩

end

end Paper60.CharacterHeckeWork.Hecke504
