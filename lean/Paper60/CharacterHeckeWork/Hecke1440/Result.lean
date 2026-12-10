import Paper60.CharacterHeckeWork.Hecke720.Result
import Paper60.CharacterHeckeWork.Hecke1440.MultiSource

/-! # Stage Hecke1440 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(1440)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 1440`, `ℓ = 7`, on the
**actual** space `S₂(Γ₀(1440)) = SH (Gamma0 1440)` with the actual operator
`HeckeInclusion.heckeGamma0 1440 7`.

Proof: old forms from level 36. All mathematical inputs are imported from the completed stage
Hecke720 (which shares source 36):
* `Hecke720.E36 = η(6τ)⁴ ∈ S₂(Γ₀(36))`, nonzero, `a₁ = 1`, with `T₇ E36 = -4 E36`
  (`Hecke720.T36_E36`, Sturm bound `12` on `Γ₀(36)`, index `72`);
* `Hecke720.trace_sq_ge_of_eigen` (reusable, any `M ∣ N`, prime `p ∤ N`): the degeneracy images
  `V_d f`, `d ∣ N/M`, are linearly independent (strictly ordered leading exponents `q^d`), lie in
  the `a`-eigenspace, and the complement contributes `≥ 0` by Petersson positivity.
`1440 = 36 · 40 = 2⁵·3²·5` and `τ(40) = 8` (`d ∈ {1, 2, 4, 5, 8, 10, 20, 40}`), so the trace is
`≥ 16 · 8 = 128 > 64`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke1440

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720

noncomputable section

/-- `1440 / 36 = 40` has the eight divisors `1, 2, 4, 5, 8, 10, 20, 40`. -/
theorem card_divisors_1440_36 : (1440 / 36 : ℕ).divisors.card = 8 := by decide

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(1440))` has dimension `≥ 8`
(the eight images `E36(dτ)`, `d ∣ 40`). -/
theorem eight_le_finrank_eigen1440 : 8 ≤ Module.finrank ℂ (eigenW 1440 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 1440) (by norm_num) (p := 7) (by norm_num) (by norm_num)
    E36_ne_zero T36_E36
  rwa [card_divisors_1440_36] at h

/-- Partial lemma: `128 ≤ Re tr(T₇² | S₂(Γ₀(1440)))`, and the trace is real. -/
theorem result' :
    128 ≤ (LinearMap.trace ℂ (SH (Gamma0 1440)) (heckeGamma0 1440 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 1440)) (heckeGamma0 1440 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_36 1440 (by norm_num) (by norm_num)
  rw [card_divisors_1440_36] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke1440).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(1440)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 1440 7`. (The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here.) -/
theorem result :
    64 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1440 7) ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 1440 (by norm_num) (by norm_num)
    (by rw [card_divisors_1440_36]; norm_num)

/-- **Corollary: every `X_Δ(1440)`.** For every `Δ ≤ (ℤ/1440)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(1440)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 1440)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 1440 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 1440 Δ) (Paper60.gammaDelta_le_gamma0 1440 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 1440 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 1440 Δ) (Paper60.gammaDelta_le_gamma0 1440 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 1440) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 1440 Δ) (Paper60.gammaDelta_le_gamma0 1440 Δ) (p := 7)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Cross-check through the reusable multi-eigenvalue lemma (`MultiSource.lean`) with the
single eigenvalue set `{-4}`: again `128 ≤ Re tr(T₇² | S₂(Γ₀(1440)))`. -/
theorem result_via_sum :
    128 ≤ (LinearMap.trace ℂ (SH (Gamma0 1440)) (heckeGamma0 1440 7 ^ 2)).re := by
  have h := (trace_sq_ge_sum_eigen (N := 1440) (p := 7) (by norm_num) {-4}).1
  rw [Finset.sum_singleton] at h
  have h8 : (8 : ℝ) ≤ Module.finrank ℂ (eigenW 1440 7 ((-4 : ℝ) : ℂ)) := by
    have := eight_le_finrank_eigen1440
    exact_mod_cast this
  nlinarith

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1440 7) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke1440
