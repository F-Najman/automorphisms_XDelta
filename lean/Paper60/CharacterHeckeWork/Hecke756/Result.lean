import Paper60.CharacterHeckeWork.Hecke504.Result

/-! # Stage Hecke756 (parent C09): `196 < Re tr(T₁₃² | S₂(Γ₀(756)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 756 = 2²·3³·7`, `ℓ = 13`,
on the **actual** space `S₂(Γ₀(756)) = SH (Gamma0 756)` with the actual operator
`HeckeInclusion.heckeGamma0 756 13`.

Proof (all inputs imported from the completed stage Hecke504, which shares source 42):
* `F42 ∈ S₂(Γ₀(42))`, an explicit difference of two eta quotients, with `T₁₃ F42 = 6 F42`
  (`Hecke504.T13_F42`, kernel-checked through the Sturm bound 16).
* `756/42 = 18` has `τ(18) = 6` divisors, giving six images `F42(dτ)`, `d ∣ 18`. They are linearly
  independent by strictly ordered leading exponents `q^d`, lie in the `6`-eigenspace of `T₁₃` on
  `S₂(Γ₀(756))`, and the Petersson complement contributes `≥ 0`
  (`Hecke720.trace_sq_ge_of_eigen` via `Hecke504.gamma0_T13_sq_ge_of_42`).
* Hence `Re tr ≥ 36·6 = 216 > 196 = (13+1)²`.

Partial (separately recorded): with the eight images `E14(dτ)`, `d ∣ 54`, in the `(-4)`-eigenspace,
the bound improves to `216 + 16·8 = 344` (`result'`).

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke756

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen)
open Paper60.CharacterHeckeWork.Hecke504 (F42 F42_ne_zero T13_F42 T13_E14
  gamma0_T13_sq_ge_of_42 gamma0_T13_sq_gt_of_42 gamma0_T13_sq_ge_of_14 gamma0_T13_sq_ge_of_42_14)
open Paper60.CharacterHeckeWork.Hecke784 (E14 E14_ne_zero)

noncomputable section

/-! ### Reusable criterion (any level `N`) -/

/-- **Reusable strict test at `ℓ = 13` from sources 42 and 14 together.** If `42 ∣ N`, `13 ∤ N`
and `196 < 36·τ(N/42) + 16·τ(N/14)` (decidable for concrete `N`), then
`196 < Re tr(T₁₃² | S₂(Γ₀(N)))`. This covers levels where `τ(N/42) ≤ 5` but the level-14
images make up the difference. -/
theorem gamma0_T13_sq_gt_of_42_14 (N : ℕ) [NeZero N]
    (h : 42 ∣ N ∧ ¬ 13 ∣ N ∧ 196 < 36 * (N / 42).divisors.card + 16 * (N / 14).divisors.card) :
    196 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).re := by
  obtain ⟨h42, h13, hc⟩ := h
  have h1 := (gamma0_T13_sq_ge_of_42_14 N h42 h13).1
  have hc' : (196 : ℝ) < 36 * ((N / 42).divisors.card : ℝ) + 16 * ((N / 14).divisors.card : ℝ) := by
    exact_mod_cast hc
  linarith

/-! ### Level 756 -/

theorem dvd_42_756 : 42 ∣ 756 := ⟨18, by norm_num⟩
theorem dvd_14_756 : 14 ∣ 756 := ⟨54, by norm_num⟩
theorem not_thirteen_dvd_756 : ¬ 13 ∣ 756 := by decide

/-- `756 / 42 = 18` has the six divisors `1, 2, 3, 6, 9, 18`. -/
theorem card_divisors_756_42 : (756 / 42 : ℕ).divisors.card = 6 := by decide

/-- `756 / 14 = 54` has the eight divisors `1, 2, 3, 6, 9, 18, 27, 54`. -/
theorem card_divisors_756_14 : (756 / 14 : ℕ).divisors.card = 8 := by decide

/-- Partial lemma: the `6`-eigenspace of `T₁₃` on `S₂(Γ₀(756))` has dimension `≥ 6`
(the images `F42(dτ)`, `d ∣ 18`). -/
theorem six_le_finrank_eigen756_six : 6 ≤ Module.finrank ℂ (eigenW 756 13 (6 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 756) dvd_42_756 (p := 13) (by norm_num) (by norm_num)
    F42_ne_zero T13_F42
  rw [card_divisors_756_42] at h
  simpa using h

/-- Partial lemma: the `(-4)`-eigenspace of `T₁₃` on `S₂(Γ₀(756))` has dimension `≥ 8`
(the images `E14(dτ)`, `d ∣ 54`). -/
theorem eight_le_finrank_eigen756_neg4 : 8 ≤ Module.finrank ℂ (eigenW 756 13 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 756) dvd_14_756 (p := 13) (by norm_num) (by norm_num)
    E14_ne_zero T13_E14
  rw [card_divisors_756_14] at h
  simpa using h

/-- Partial lemma (source 42 alone): `216 ≤ Re tr(T₁₃² | S₂(Γ₀(756)))`; already strict. -/
theorem source42_only :
    216 ≤ (LinearMap.trace ℂ (SH (Gamma0 756)) (heckeGamma0 756 13 ^ 2)).re := by
  have h := (gamma0_T13_sq_ge_of_42 756 dvd_42_756 not_thirteen_dvd_756).1
  rw [card_divisors_756_42] at h
  norm_num at h
  linarith

/-- Partial lemma (source 14 alone): `128 ≤ Re tr(T₁₃² | S₂(Γ₀(756)))` (not enough by itself). -/
theorem source14_only :
    128 ≤ (LinearMap.trace ℂ (SH (Gamma0 756)) (heckeGamma0 756 13 ^ 2)).re := by
  have h := (gamma0_T13_sq_ge_of_14 756 dvd_14_756 not_thirteen_dvd_756).1
  rw [card_divisors_756_14] at h
  norm_num at h
  linarith

/-- Partial lemma: `344 ≤ Re tr(T₁₃² | S₂(Γ₀(756)))`, and the trace is real. -/
theorem result' :
    344 ≤ (LinearMap.trace ℂ (SH (Gamma0 756)) (heckeGamma0 756 13 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 756)) (heckeGamma0 756 13 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T13_sq_ge_of_42_14 756 dvd_42_756 not_thirteen_dvd_756
  rw [card_divisors_756_42, card_divisors_756_14] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke756).** `(13 + 1)² = 196 < Re tr(T₁₃² | S₂(Γ₀(756)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 756 13`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    196 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 756 13) ^ 2)).re := by
  have h := source42_only
  linarith

/-- The endpoint also follows from Hecke504's reusable criterion directly. -/
theorem result_via_criterion :
    196 < (LinearMap.trace ℂ (SH (Gamma0 756)) (heckeGamma0 756 13 ^ 2)).re :=
  gamma0_T13_sq_gt_of_42 756 ⟨dvd_42_756, not_thirteen_dvd_756, by decide⟩

/-- **Corollary: every `X_Δ(756)`.** For every `Δ ≤ (ℤ/756)ˣ`, the paper's
`S₁₃ = tr(⟨13⟩⁻¹T₁₃² | S₂(Γ_Δ(756)))` satisfies `196 < Re S₁₃` and `Im S₁₃ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 756)ˣ) :
    196 < (LinearMap.trace ℂ (SDelta 756 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 756 Δ) (Paper60.gammaDelta_le_gamma0 756 Δ) 13
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 756 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 756 Δ) (Paper60.gammaDelta_le_gamma0 756 Δ) 13
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 756) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 756 Δ) (Paper60.gammaDelta_le_gamma0 756 Δ) (p := 13)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 196 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 756 13) ^ 2)).re := result

/-- Reuse check of the new two-source criterion at 756: `36·6 + 16·8 = 344 > 196`. -/
example : 196 < (LinearMap.trace ℂ (SH (Gamma0 756)) (heckeGamma0 756 13 ^ 2)).re :=
  gamma0_T13_sq_gt_of_42_14 756 ⟨dvd_42_756, not_thirteen_dvd_756, by decide⟩

end

end Paper60.CharacterHeckeWork.Hecke756
