import Paper60.CharacterHeckeWork.Hecke720.Result

/-! # Stage Hecke1080 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(1080)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 1080`, `ℓ = 7`, on the
**actual** space `S₂(Γ₀(1080)) = SH (Gamma0 1080)` with the actual operator
`HeckeInclusion.heckeGamma0 1080 7`.

Proof: old forms from level 36. All mathematical inputs are imported from the completed stage
Hecke720 (which shares source 36):
* `Hecke720.E36 = η(6τ)⁴ ∈ S₂(Γ₀(36))`, nonzero, with `T₇ E36 = -4 E36` (`Hecke720.T36_E36`);
* `Hecke720.trace_sq_ge_of_eigen` (reusable, any `M ∣ N`, prime `p ∤ N`): linearly independent
  degeneracy images `V_d f`, `d ∣ N/M`, plus Petersson positivity on the complement.
`1080 = 36 · 30` and `τ(30) = 8` (`d ∈ {1, 2, 3, 5, 6, 10, 15, 30}`), so the trace is
`≥ 16 · 8 = 128 > 64`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke1080

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720

noncomputable section

/-- `1080 / 36 = 30` has the eight divisors `1, 2, 3, 5, 6, 10, 15, 30`. -/
theorem card_divisors_1080_36 : (1080 / 36 : ℕ).divisors.card = 8 := by decide

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(1080))` has dimension `≥ 8`
(the eight images `E36(dτ)`, `d ∣ 30`). -/
theorem eight_le_finrank_eigen1080 : 8 ≤ Module.finrank ℂ (eigenW 1080 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 1080) (by norm_num) (p := 7) (by norm_num) (by norm_num)
    E36_ne_zero T36_E36
  rwa [card_divisors_1080_36] at h

/-- Partial lemma: `128 ≤ Re tr(T₇² | S₂(Γ₀(1080)))`, and the trace is real. -/
theorem result' :
    128 ≤ (LinearMap.trace ℂ (SH (Gamma0 1080)) (heckeGamma0 1080 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 1080)) (heckeGamma0 1080 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_36 1080 (by norm_num) (by norm_num)
  rw [card_divisors_1080_36] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Reusable (decidable form).** For `N` with `36 ∣ N`, `7 ∤ N`, the strict test
`64 < Re tr(T₇² | S₂(Γ₀(N)))` follows from `5 ≤ τ(N/36)`; the bundled side condition is closed
by `decide` for concrete `N`. Re-export of `Hecke720.gamma0_T7_sq_gt_of_36`. -/
theorem gamma0_T7_sq_gt_of_36' (N : ℕ) [NeZero N]
    (h : 36 ∣ N ∧ ¬ 7 ∣ N ∧ 5 ≤ (N / 36).divisors.card) :
    64 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 N h.1 h.2.1 h.2.2

/-- **Endpoint (stage Hecke1080).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(1080)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 1080 7`. (The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here.) -/
theorem result :
    64 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1080 7) ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 1080 (by norm_num) (by norm_num)
    (by rw [card_divisors_1080_36]; norm_num)

/-- **Corollary: every `X_Δ(1080)`.** For every `Δ ≤ (ℤ/1080)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(1080)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 1080)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 1080 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 1080 Δ) (Paper60.gammaDelta_le_gamma0 1080 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 1080 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 1080 Δ) (Paper60.gammaDelta_le_gamma0 1080 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 1080) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 1080 Δ) (Paper60.gammaDelta_le_gamma0 1080 Δ) (p := 7)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1080 7) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke1080
