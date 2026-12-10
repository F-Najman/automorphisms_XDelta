import Paper60.CharacterHeckeWork.Hecke600.Source30
import Paper60.CharacterHeckeWork.Hecke540.Result

/-! # Stage Hecke600 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(600)))`

This is the strict trace test of Proposition 4.1(a) at the residual level `N = 600 = 2³·3·5²` with
`ℓ = 7`. It is stated on the **actual** space `S₂(Γ₀(600)) = SH (Gamma0 600)` with the actual
operator `HeckeInclusion.heckeGamma0 600 7`.

Proof: old forms from the level-30 form `F30 = η(3τ)η(5τ)η(6τ)η(10τ) - η(τ)η(2τ)η(15τ)η(30τ)`.
* `T₇ F30 = -4 F30` (`Source30.T7_F30`, new here).
* `600/30 = 20` has `τ(20) = 6` divisors, so there are six images `F30(dτ)`, `d ∣ 20`.
* They are linearly independent, because their leading exponents `q^d` are strictly ordered
  (`Hecke720.linearIndependent_V`).
* They lie in the `(-4)`-eigenspace of `T₇` on `S₂(Γ₀(600))`.
* The Petersson complement contributes `≥ 0` (`Hecke720.trace_sq_ge_of_eigen`).
* So the contribution is `16·6 = 96 > 64`.

In addition, the eight images `E20(dτ)`, `d ∣ 30`, of the level-20 form `η(2τ)²η(10τ)²`
(`T₇ = 2`, from Hecke540) lie in the `2`-eigenspace. Eigenspaces for different eigenvalues are
independent (`Hecke1440.trace_sq_ge_of_two_eigen`), so the total is `≥ 96 + 32 = 128`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke600

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen trace_sq_ge_of_eigen)
open Paper60.CharacterHeckeWork.Hecke640 (E20 E20_ne_zero)
open Paper60.CharacterHeckeWork.Hecke540 (T7_E20 T7_E20_real gamma0_T7_sq_ge_of_20)
open Paper60.CharacterHeckeWork.Hecke1440 (trace_sq_ge_of_two_eigen)

noncomputable section

/-! ### Reusable lemmas (any level `N`) -/

/-- **Reusable level-30 bound at `ℓ = 7`.** For `30 ∣ N`, `7 ∤ N`:
`16 · τ(N/30) ≤ Re tr(T₇² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T7_sq_ge_of_30 (N : ℕ) [NeZero N] (h30 : 30 ∣ N) (h7 : ¬ 7 ∣ N) :
    16 * ((N / 30).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7
  have h := trace_sq_ge_of_eigen h30 (p := 7) (by norm_num) hpN F30_ne_zero T7_F30_real
  norm_num at h
  exact h

/-- **Reusable strict test from source 30.** If `30 ∣ N`, `7 ∤ N` and `4 < τ(N/30)`
(decidable for concrete `N`), then `64 < Re tr(T₇² | S₂(Γ₀(N)))`. -/
theorem gamma0_T7_sq_gt_of_30 (N : ℕ) [NeZero N]
    (h : 30 ∣ N ∧ ¬ 7 ∣ N ∧ 4 < (N / 30).divisors.card) :
    64 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re := by
  obtain ⟨h30, h7, hc⟩ := h
  have h1 := (gamma0_T7_sq_ge_of_30 N h30 h7).1
  have hc' : (5 : ℝ) ≤ ((N / 30).divisors.card : ℝ) := by exact_mod_cast hc
  linarith

/-- **Reusable two-source bound at `ℓ = 7` (sources 30 and 20).** For `30 ∣ N`, `20 ∣ N`,
`7 ∤ N`: `16 · τ(N/30) + 4 · τ(N/20) ≤ Re tr(T₇² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T7_sq_ge_of_30_20 (N : ℕ) [NeZero N] (h30 : 30 ∣ N) (h20 : 20 ∣ N)
    (h7 : ¬ 7 ∣ N) :
    16 * ((N / 30).divisors.card : ℝ) + 4 * ((N / 20).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7
  have h := trace_sq_ge_of_two_eigen h30 h20 (p := 7) (by norm_num) hpN F30_ne_zero E20_ne_zero
    T7_F30_real T7_E20_real (by norm_num)
  norm_num at h
  exact h

/-- **Reusable strict test from sources 30 and 20.** If `30 ∣ N`, `20 ∣ N`, `7 ∤ N` and
`16 < 4 τ(N/30) + τ(N/20)`, then `64 < Re tr(T₇² | S₂(Γ₀(N)))`. -/
theorem gamma0_T7_sq_gt_of_30_20 (N : ℕ) [NeZero N]
    (h : 30 ∣ N ∧ 20 ∣ N ∧ ¬ 7 ∣ N ∧
      16 < 4 * (N / 30).divisors.card + (N / 20).divisors.card) :
    64 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re := by
  obtain ⟨h30, h20, h7, hc⟩ := h
  have h1 := (gamma0_T7_sq_ge_of_30_20 N h30 h20 h7).1
  have hc' : (16 : ℝ) < 4 * ((N / 30).divisors.card : ℝ) + ((N / 20).divisors.card : ℝ) := by
    exact_mod_cast hc
  linarith

/-! ### Level 600 -/

/-- `600 / 30 = 20` has the six divisors `1, 2, 4, 5, 10, 20`. -/
theorem card_divisors_600_30 : (600 / 30 : ℕ).divisors.card = 6 := by decide

/-- `600 / 20 = 30` has the eight divisors `1, 2, 3, 5, 6, 10, 15, 30`. -/
theorem card_divisors_600_20 : (600 / 20 : ℕ).divisors.card = 8 := by decide

theorem dvd_30_600 : 30 ∣ 600 := ⟨20, by norm_num⟩
theorem dvd_20_600 : 20 ∣ 600 := ⟨30, by norm_num⟩
theorem not_seven_dvd_600 : ¬ 7 ∣ 600 := by decide

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(600))` has dimension `≥ 6`
(the images `F30(dτ)`, `d ∣ 20`). -/
theorem six_le_finrank_eigen600_neg4 : 6 ≤ Module.finrank ℂ (eigenW 600 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 600) dvd_30_600 (p := 7) (by norm_num) (by norm_num)
    F30_ne_zero T7_F30
  rw [card_divisors_600_30] at h
  simpa using h

/-- Partial lemma: the `2`-eigenspace of `T₇` on `S₂(Γ₀(600))` has dimension `≥ 8`
(the images `E20(dτ)`, `d ∣ 30`). -/
theorem eight_le_finrank_eigen600_two : 8 ≤ Module.finrank ℂ (eigenW 600 7 (2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 600) dvd_20_600 (p := 7) (by norm_num) (by norm_num)
    E20_ne_zero T7_E20
  rw [card_divisors_600_20] at h
  simpa using h

/-- Partial lemma (source 30 alone): `96 ≤ Re tr(T₇² | S₂(Γ₀(600)))`; already strict. -/
theorem source30_only : 96 ≤ (LinearMap.trace ℂ (SH (Gamma0 600)) (heckeGamma0 600 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_30 600 dvd_30_600 not_seven_dvd_600).1
  rw [card_divisors_600_30] at h
  norm_num at h
  linarith

/-- Partial lemma (source 20 alone): `32 ≤ Re tr(T₇² | S₂(Γ₀(600)))` (not enough). -/
theorem source20_only : 32 ≤ (LinearMap.trace ℂ (SH (Gamma0 600)) (heckeGamma0 600 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_20 600 dvd_20_600 not_seven_dvd_600).1
  rw [card_divisors_600_20] at h
  norm_num at h
  linarith

/-- Partial lemma: `128 ≤ Re tr(T₇² | S₂(Γ₀(600)))`, and the trace is real. -/
theorem result' :
    128 ≤ (LinearMap.trace ℂ (SH (Gamma0 600)) (heckeGamma0 600 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 600)) (heckeGamma0 600 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_30_20 600 dvd_30_600 dvd_20_600 not_seven_dvd_600
  rw [card_divisors_600_30, card_divisors_600_20] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke600).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(600)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 600 7`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    64 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 600 7) ^ 2)).re := by
  have h := source30_only
  linarith

/-- **Corollary: every `X_Δ(600)`.** For every `Δ ≤ (ℤ/600)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(600)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 600)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 600 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 600 Δ) (Paper60.gammaDelta_le_gamma0 600 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 600 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 600 Δ) (Paper60.gammaDelta_le_gamma0 600 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 600) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 600 Δ) (Paper60.gammaDelta_le_gamma0 600 Δ) (p := 7)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 600 7) ^ 2)).re := result

/-- Reuse check at 540 (stage Hecke540 owns its endpoint): `16·τ(18) = 96`. -/
example : 64 < (LinearMap.trace ℂ (SH (Gamma0 540)) (heckeGamma0 540 7 ^ 2)).re :=
  gamma0_T7_sq_gt_of_30 540 ⟨⟨18, by norm_num⟩, by decide, by decide⟩

/-- Reuse check at 900 (stage Hecke900 owns its endpoint): `16·τ(30) = 128`. -/
example : 64 < (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re :=
  gamma0_T7_sq_gt_of_30 900 ⟨⟨30, by norm_num⟩, by decide, by decide⟩

end

end Paper60.CharacterHeckeWork.Hecke600
