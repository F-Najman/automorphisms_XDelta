import Paper60.CharacterHeckeWork.Hecke720.Result
import Paper60.CharacterHeckeWork.Hecke6912.Reusable

/-! # Stage Hecke6912 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(6912)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 6912 = 2⁸·3³`, `ℓ = 7`,
on the **actual** space `S₂(Γ₀(6912)) = SH (Gamma0 6912)` with the actual operator
`HeckeInclusion.heckeGamma0 6912 7`.

Proof: oldforms from level 36. These inputs are imported from the completed stage Hecke720,
which shares source 36:
* `Hecke720.E36 = η(6τ)⁴ ∈ S₂(Γ₀(36))`: nonzero, `a₁ = 1`, and `T₇ E36 = -4 E36`
  (`Hecke720.T36_E36`; Sturm bound `12` on `Γ₀(36)`, index `72`, kernel-checked).
* `Hecke720.trace_sq_ge_of_eigen` (reusable degeneracy multiplicity bound): the images `V_d E36`
  for `d ∣ N/36` are linearly independent, since their leading exponents `q^d` are strictly
  ordered. They lie in the `-4`-eigenspace of `T₇` (`7 ∤ N`). The Petersson complement
  contributes `≥ 0`.

`6912 / 36 = 192 = 2⁶·3`, so `τ(192) = 14`, with
`d ∈ {1,2,3,4,6,8,12,16,24,32,48,64,96,192}`. The trace is therefore `≥ 16 · 14 = 224 > 64`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke6912

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720

noncomputable section

/-- `6912 / 36 = 192` has the fourteen divisors `1,2,3,4,6,8,12,16,24,32,48,64,96,192`. -/
theorem card_divisors_6912_36 : (6912 / 36 : ℕ).divisors.card = 14 := by decide

theorem dvd_36_6912 : 36 ∣ 6912 := ⟨192, by norm_num⟩

theorem not_seven_dvd_6912 : ¬ 7 ∣ 6912 := by decide

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(6912))` has dimension `≥ 14`
(the fourteen images `E36(dτ)`, `d ∣ 192`). -/
theorem fourteen_le_finrank_eigen6912 : 14 ≤ Module.finrank ℂ (eigenW 6912 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 6912) dvd_36_6912 (p := 7) (by norm_num) (by norm_num)
    E36_ne_zero T36_E36
  rwa [card_divisors_6912_36] at h

/-- Partial lemma: `224 ≤ Re tr(T₇² | S₂(Γ₀(6912)))`, and the trace is real. -/
theorem result' :
    224 ≤ (LinearMap.trace ℂ (SH (Gamma0 6912)) (heckeGamma0 6912 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 6912)) (heckeGamma0 6912 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_36 6912 dvd_36_6912 not_seven_dvd_6912
  rw [card_divisors_6912_36] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke6912).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(6912)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 6912 7`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    64 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 6912 7) ^ 2)).re :=
  gamma0_T7_sq_gt_of_36 6912 dvd_36_6912 not_seven_dvd_6912
    (by rw [card_divisors_6912_36]; norm_num)

/-- `T₇ E36 = -4 E36` with an integer eigenvalue, for the generic test in `Reusable.lean`. -/
theorem T36_E36_int : heckeGamma0 36 7 E36 = (((-4 : ℤ)) : ℂ) • E36 := by
  rw [T36_E36]; norm_num

/-- Cross-check through the source-agnostic strict test `gamma0_Tp_sq_gt_of_eigen_int`
(`Reusable.lean`). The side condition `64 < 4² · τ(192) = 224` is checked by `decide`. -/
theorem result_via_generic :
    ((7 : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 6912)) (heckeGamma0 6912 7 ^ 2)).re :=
  gamma0_Tp_sq_gt_of_eigen_int (N := 6912) dvd_36_6912 (p := 7) (by norm_num) (by norm_num)
    E36_ne_zero T36_E36_int (by decide)

/-- **Corollary: every `X_Δ(6912)`.** For every `Δ ≤ (ℤ/6912)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(6912)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 6912)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 6912 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 6912 Δ) (Paper60.gammaDelta_le_gamma0 6912 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 6912 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 6912 Δ) (Paper60.gammaDelta_le_gamma0 6912 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 6912) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 6912 Δ) (Paper60.gammaDelta_le_gamma0 6912 Δ) (p := 7)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 6912 7) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke6912
