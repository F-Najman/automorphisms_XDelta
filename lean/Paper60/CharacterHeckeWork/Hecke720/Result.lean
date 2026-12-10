import Paper60.CharacterHeckeWork.Hecke720.Source36
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity

/-! # Stage Hecke720 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(720)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 720`, `ℓ = 7`, on the
**actual** space `S₂(Γ₀(720)) = SH (Gamma0 720)` with the actual operator
`HeckeInclusion.heckeGamma0 720 7` (Tau Ceti's `T₇` on `S₂(Γ₁(720))`, restricted to `Γ₀(720)`).

Proof (old forms from level 36).
1. `Source36.lean`: `E36 = η(6τ)⁴ ∈ S₂(Γ₀(36))` is an actual nonzero cusp form with
   `T₇ E36 = -4 E36` (`T36_E36`, Sturm bound `12` on `Γ₀(36)`).
2. `Multiplicity.lean` (reusable for any `M ∣ N`, prime `p ∤ N`): the degeneracy images
   `E36(dτ)`, `d ∣ N/36`, are linearly independent `-4`-eigenforms of `T₇` on `S₂(Γ₀(N))`; with
   Petersson positivity on the complement, `16 · τ(N/36) ≤ Re tr(T₇² | S₂(Γ₀(N)))`.
3. `720 = 36 · 20`, `τ(20) = 6` (`d ∈ {1, 2, 4, 5, 10, 20}`), so the trace is `≥ 96 > 64`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke720

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

theorem T36_E36_real : heckeGamma0 36 7 E36 = (((-4 : ℝ)) : ℂ) • E36 := by
  rw [T36_E36]
  norm_num

/-- **Reusable level-36 bound.** For every `N` with `36 ∣ N` and `7 ∤ N`,
`16 · τ(N/36) ≤ Re tr(T₇² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T7_sq_ge_of_36 (N : ℕ) [NeZero N] (h36 : 36 ∣ N) (h7 : ¬ 7 ∣ N) :
    16 * ((N / 36).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7
  have h := trace_sq_ge_of_eigen h36 (p := 7) (by norm_num) hpN E36_ne_zero T36_E36_real
  norm_num at h
  exact h

/-- **Reusable strict test from source 36.** If `36 ∣ N`, `7 ∤ N` and `τ(N/36) ≥ 5`, then
`(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(N)))`. -/
theorem gamma0_T7_sq_gt_of_36 (N : ℕ) [NeZero N] (h36 : 36 ∣ N) (h7 : ¬ 7 ∣ N)
    (h5 : 5 ≤ (N / 36).divisors.card) :
    64 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_36 N h36 h7).1
  have h5' : (5 : ℝ) ≤ (N / 36).divisors.card := by exact_mod_cast h5
  linarith

/-- `720 / 36 = 20` has the six divisors `1, 2, 4, 5, 10, 20`. -/
theorem card_divisors_720_36 : (720 / 36 : ℕ).divisors.card = 6 := by decide

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(720))` has dimension `≥ 6`. -/
theorem six_le_finrank_eigen720 : 6 ≤ Module.finrank ℂ (eigenW 720 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 720) (by norm_num) (p := 7) (by norm_num) (by norm_num)
    E36_ne_zero T36_E36
  rwa [card_divisors_720_36] at h

/-- Partial lemma: `96 ≤ Re tr(T₇² | S₂(Γ₀(720)))`, and the trace is real. -/
theorem result' :
    96 ≤ (LinearMap.trace ℂ (SH (Gamma0 720)) (heckeGamma0 720 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 720)) (heckeGamma0 720 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_36 720 (by norm_num) (by norm_num)
  rw [card_divisors_720_36] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke720).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(720)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 720 7`. (The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here.) -/
theorem result :
    64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 720 7) ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 720 (by norm_num) (by norm_num) (by rw [card_divisors_720_36]; norm_num)

/-- **Corollary: every `X_Δ(720)`.** For every `Δ ≤ (ℤ/720)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(720)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 720)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 720 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 720 Δ) (Paper60.gammaDelta_le_gamma0 720 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 720 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 720 Δ) (Paper60.gammaDelta_le_gamma0 720 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 720) dvd_rfl (Paper60.gamma1_le_gammaDelta 720 Δ)
    (Paper60.gammaDelta_le_gamma0 720 Δ) (p := 7) (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 720 7) ^ 2)).re := result

/-! Reuse checks for the other source-36 levels at `ℓ = 7` (not stage endpoints here). -/

example : 64 < (LinearMap.trace ℂ (SH (Gamma0 1080)) (heckeGamma0 1080 7 ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 1080 (by norm_num) (by norm_num) (by decide)

example : 64 < (LinearMap.trace ℂ (SH (Gamma0 1440)) (heckeGamma0 1440 7 ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 1440 (by norm_num) (by norm_num) (by decide)

example : 64 < (LinearMap.trace ℂ (SH (Gamma0 6912)) (heckeGamma0 6912 7 ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 6912 (by norm_num) (by norm_num) (by decide)

end

end Paper60.CharacterHeckeWork.Hecke720
