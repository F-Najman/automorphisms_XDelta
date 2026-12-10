import Paper60.CharacterHeckeWork.Hecke540.Source20T7
import Paper60.CharacterHeckeWork.Hecke720.Result
import Paper60.CharacterHeckeWork.Hecke1440.MultiSource

/-! # Stage Hecke540 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(540)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 540 = 2²·3³·5`, `ℓ = 7`, on
the **actual** space `S₂(Γ₀(540)) = SH (Gamma0 540)` with the actual operator
`HeckeInclusion.heckeGamma0 540 7`.

Proof: old forms from two sources with **distinct** `T₇`-eigenvalues.
* level 36: `Hecke720.E36 = η(6τ)⁴`, `T₇ E36 = -4 E36` (imported); `540/36 = 15`, `τ(15) = 4`
  images `E36(dτ)`, contribution `16·4 = 64` (alone not strict);
* level 20: `Hecke640.E20 = η(2τ)²η(10τ)²`, `T₇ E20 = 2 E20` (`Source20T7.T7_E20`, new here);
  `540/20 = 27`, `τ(27) = 4` images `E20(dτ)`, contribution `4·4 = 16`.
Each family is linearly independent (strictly ordered leading exponents `q^d`), the two eigenspaces
are independent (distinct eigenvalues), and the Petersson complement contributes `≥ 0`
(`Hecke1440.trace_sq_ge_of_two_eigen`). Total `≥ 80 > 64`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke540

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (E36 E36_ne_zero T36_E36_real eigenW
  card_le_finrank_eigen trace_sq_ge_of_eigen)
open Paper60.CharacterHeckeWork.Hecke640 (E20 E20_ne_zero)
open Paper60.CharacterHeckeWork.Hecke1440 (trace_sq_ge_of_two_eigen)

noncomputable section

/-! ### Reusable lemmas (any level `N`) -/

/-- **Reusable level-20 bound at `ℓ = 7`.** For `20 ∣ N`, `7 ∤ N`:
`4 · τ(N/20) ≤ Re tr(T₇² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T7_sq_ge_of_20 (N : ℕ) [NeZero N] (h20 : 20 ∣ N) (h7 : ¬ 7 ∣ N) :
    4 * ((N / 20).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7
  have h := trace_sq_ge_of_eigen h20 (p := 7) (by norm_num) hpN E20_ne_zero T7_E20_real
  norm_num at h
  exact h

/-- **Reusable two-source bound at `ℓ = 7` (sources 36 and 20).** For `36 ∣ N`, `20 ∣ N`, `7 ∤ N`:
`16 · τ(N/36) + 4 · τ(N/20) ≤ Re tr(T₇² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T7_sq_ge_of_36_20 (N : ℕ) [NeZero N] (h36 : 36 ∣ N) (h20 : 20 ∣ N)
    (h7 : ¬ 7 ∣ N) :
    16 * ((N / 36).divisors.card : ℝ) + 4 * ((N / 20).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7
  have h := trace_sq_ge_of_two_eigen h36 h20 (p := 7) (by norm_num) hpN E36_ne_zero E20_ne_zero
    T36_E36_real T7_E20_real (by norm_num)
  norm_num at h
  exact h

/-- **Reusable strict test from sources 36 and 20.** If `36 ∣ N`, `20 ∣ N`, `7 ∤ N` and
`16 < 4 τ(N/36) + τ(N/20)` (decidable for concrete `N`), then `64 < Re tr(T₇² | S₂(Γ₀(N)))`. -/
theorem gamma0_T7_sq_gt_of_36_20 (N : ℕ) [NeZero N]
    (h : 36 ∣ N ∧ 20 ∣ N ∧ ¬ 7 ∣ N ∧
      16 < 4 * (N / 36).divisors.card + (N / 20).divisors.card) :
    64 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re := by
  obtain ⟨h36, h20, h7, hc⟩ := h
  have h1 := (gamma0_T7_sq_ge_of_36_20 N h36 h20 h7).1
  have hc' : (16 : ℝ) < 4 * ((N / 36).divisors.card : ℝ) + ((N / 20).divisors.card : ℝ) := by
    exact_mod_cast hc
  linarith

/-! ### Level 540 -/

/-- `540 / 36 = 15` has the four divisors `1, 3, 5, 15`. -/
theorem card_divisors_540_36 : (540 / 36 : ℕ).divisors.card = 4 := by decide

/-- `540 / 20 = 27` has the four divisors `1, 3, 9, 27`. -/
theorem card_divisors_540_20 : (540 / 20 : ℕ).divisors.card = 4 := by decide

theorem dvd_36_540 : 36 ∣ 540 := ⟨15, by norm_num⟩
theorem dvd_20_540 : 20 ∣ 540 := ⟨27, by norm_num⟩
theorem not_seven_dvd_540 : ¬ 7 ∣ 540 := by decide

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(540))` has dimension `≥ 4`
(the images `E36(dτ)`, `d ∣ 15`). -/
theorem four_le_finrank_eigen540_neg4 : 4 ≤ Module.finrank ℂ (eigenW 540 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 540) dvd_36_540 (p := 7) (by norm_num) (by norm_num)
    E36_ne_zero Hecke720.T36_E36
  rw [card_divisors_540_36] at h
  simpa using h

/-- Partial lemma: the `2`-eigenspace of `T₇` on `S₂(Γ₀(540))` has dimension `≥ 4`
(the images `E20(dτ)`, `d ∣ 27`). -/
theorem four_le_finrank_eigen540_two : 4 ≤ Module.finrank ℂ (eigenW 540 7 (2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 540) dvd_20_540 (p := 7) (by norm_num) (by norm_num)
    E20_ne_zero T7_E20
  rw [card_divisors_540_20] at h
  simpa using h

/-- Partial lemma (source 36 alone): `64 ≤ Re tr(T₇² | S₂(Γ₀(540)))` — not strict. -/
theorem source36_only : 64 ≤ (LinearMap.trace ℂ (SH (Gamma0 540)) (heckeGamma0 540 7 ^ 2)).re := by
  have h := (Hecke720.gamma0_T7_sq_ge_of_36 540 dvd_36_540 not_seven_dvd_540).1
  rw [card_divisors_540_36] at h
  norm_num at h
  linarith

/-- Partial lemma (source 20 alone): `16 ≤ Re tr(T₇² | S₂(Γ₀(540)))`. -/
theorem source20_only : 16 ≤ (LinearMap.trace ℂ (SH (Gamma0 540)) (heckeGamma0 540 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_20 540 dvd_20_540 not_seven_dvd_540).1
  rw [card_divisors_540_20] at h
  norm_num at h
  linarith

/-- Partial lemma: `80 ≤ Re tr(T₇² | S₂(Γ₀(540)))`, and the trace is real. -/
theorem result' :
    80 ≤ (LinearMap.trace ℂ (SH (Gamma0 540)) (heckeGamma0 540 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 540)) (heckeGamma0 540 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_36_20 540 dvd_36_540 dvd_20_540 not_seven_dvd_540
  rw [card_divisors_540_36, card_divisors_540_20] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke540).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(540)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 540 7`. (The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here.) -/
theorem result :
    64 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 540 7) ^ 2)).re := by
  have h := result'.1
  linarith

/-- **Corollary: every `X_Δ(540)`.** For every `Δ ≤ (ℤ/540)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(540)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 540)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 540 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 540 Δ) (Paper60.gammaDelta_le_gamma0 540 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 540 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 540 Δ) (Paper60.gammaDelta_le_gamma0 540 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 540) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 540 Δ) (Paper60.gammaDelta_le_gamma0 540 Δ) (p := 7)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 540 7) ^ 2)).re := result

/-- Reuse check at 900 (stage Hecke900 owns its endpoint): `16·τ(25) + 4·τ(45) = 48 + 24 = 72`. -/
example : 64 < (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re :=
  gamma0_T7_sq_gt_of_36_20 900 ⟨⟨25, by norm_num⟩, ⟨45, by norm_num⟩, by decide, by decide⟩

end

end Paper60.CharacterHeckeWork.Hecke540
