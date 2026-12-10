import Paper60.CharacterHeckeWork.Hecke640.Source20
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity
import Paper60.CharacterHeckeWork.Hecke6912.Reusable

/-! # Stage Hecke640 (parent C09): `16 < Re tr(T₃² | S₂(Γ₀(640)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 640 = 2⁷·5`, `ℓ = 3`,
on the **actual** space `S₂(Γ₀(640)) = SH (Gamma0 640)` with the actual operator
`HeckeInclusion.heckeGamma0 640 3`.

Proof: oldforms from level 20.
* `E20 = η(2τ)²η(10τ)² ∈ S₂(Γ₀(20))` is nonzero (`a₁ = 1`) and `T₃ E20 = -2 E20`
  (`Source20.lean`; Sturm bound `6` on `Γ₀(20)`, index `36`, kernel-checked).
* `Hecke720.trace_sq_ge_of_eigen` (reusable degeneracy multiplicity bound) takes it from there.
  The images `V_d E20 = E20(dτ)` for `d ∣ 640/20 = 32` are linearly independent, because
  their leading exponents `q^d` are strictly ordered. They lie in the `-2`-eigenspace of `T₃`,
  since `3 ∤ 640`. The Petersson complement contributes `≥ 0`.

`τ(32) = 6` (`d ∈ {1,2,4,8,16,32}`), so the trace is `≥ 4 · 6 = 24 > 16 = (3+1)²`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke640

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen trace_sq_ge_of_eigen)
open Paper60.CharacterHeckeWork.Hecke6912 (gamma0_Tp_sq_gt_of_eigen_int)

noncomputable section

theorem T20_E20_real : heckeGamma0 20 3 E20 = (((-2 : ℝ)) : ℂ) • E20 := by
  rw [T20_E20]; norm_num

/-! ### Reusable for every level `N` with `20 ∣ N`, `3 ∤ N` (e.g. 640, 800) -/

/-- **Source-20 multiplicity bound at `ℓ = 3`.** For `20 ∣ N`, `3 ∤ N`:
`4 · τ(N/20) ≤ Re tr(T₃² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T3_sq_ge_of_20 (N : ℕ) [NeZero N] (h20 : 20 ∣ N) (h3 : ¬ 3 ∣ N) :
    4 * ((N / 20).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 3 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 3 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := trace_sq_ge_of_eigen h20 (p := 3) Nat.prime_three
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3) E20_ne_zero T20_E20_real
  refine ⟨?_, him⟩
  norm_num at h
  linarith

/-- **Source-20 strict trace test at `ℓ = 3`.** For `20 ∣ N`, `3 ∤ N` and `τ(N/20) ≥ 5`:
`16 = (3+1)² < Re tr(T₃² | S₂(Γ₀(N)))`. -/
theorem gamma0_T3_sq_gt_of_20 (N : ℕ) [NeZero N] (h20 : 20 ∣ N) (h3 : ¬ 3 ∣ N)
    (h5 : 5 ≤ (N / 20).divisors.card) :
    16 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 3 ^ 2)).re := by
  have h := (gamma0_T3_sq_ge_of_20 N h20 h3).1
  have h5' : (5 : ℝ) ≤ ((N / 20).divisors.card : ℝ) := by exact_mod_cast h5
  linarith

/-! ### Level 640 -/

/-- `640 / 20 = 32` has the six divisors `1, 2, 4, 8, 16, 32`. -/
theorem card_divisors_640_20 : (640 / 20 : ℕ).divisors.card = 6 := by decide

theorem dvd_20_640 : 20 ∣ 640 := ⟨32, by norm_num⟩

theorem not_three_dvd_640 : ¬ 3 ∣ 640 := by decide

/-- Partial lemma: the `-2`-eigenspace of `T₃` on `S₂(Γ₀(640))` has dimension `≥ 6`
(the six images `E20(dτ)`, `d ∣ 32`). -/
theorem six_le_finrank_eigen640 : 6 ≤ Module.finrank ℂ (eigenW 640 3 (-2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 640) dvd_20_640 (p := 3) Nat.prime_three (by norm_num)
    E20_ne_zero T20_E20
  rwa [card_divisors_640_20] at h

/-- Partial lemma: `24 ≤ Re tr(T₃² | S₂(Γ₀(640)))`, and the trace is real. -/
theorem result' :
    24 ≤ (LinearMap.trace ℂ (SH (Gamma0 640)) (heckeGamma0 640 3 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 640)) (heckeGamma0 640 3 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T3_sq_ge_of_20 640 dvd_20_640 not_three_dvd_640
  rw [card_divisors_640_20] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- Cross-check through the source-agnostic strict test `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`.
The side condition `16 < 2² · τ(32) = 24` is checked by `decide`. -/
theorem result_via_generic :
    ((3 : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 640)) (heckeGamma0 640 3 ^ 2)).re :=
  gamma0_Tp_sq_gt_of_eigen_int (N := 640) dvd_20_640 (p := 3) Nat.prime_three (by norm_num)
    E20_ne_zero T20_E20_int (by decide)

/-- **Endpoint (stage Hecke640).** `(3 + 1)² = 16 < Re tr(T₃² | S₂(Γ₀(640)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 640 3`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    16 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 640 3) ^ 2)).re :=
  gamma0_T3_sq_gt_of_20 640 dvd_20_640 not_three_dvd_640
    (by rw [card_divisors_640_20]; norm_num)

/-- **Corollary: every `X_Δ(640)`.** For every `Δ ≤ (ℤ/640)ˣ`, the paper's
`S₃ = tr(⟨3⟩⁻¹T₃² | S₂(Γ_Δ(640)))` satisfies `16 < Re S₃` and `Im S₃ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 640)ˣ) :
    16 < (LinearMap.trace ℂ (SDelta 640 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 640 Δ) (Paper60.gammaDelta_le_gamma0 640 Δ) 3
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 640 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 640 Δ) (Paper60.gammaDelta_le_gamma0 640 Δ) 3
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 640) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 640 Δ) (Paper60.gammaDelta_le_gamma0 640 Δ) (p := 3)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Reuse check (example only; the endpoint belongs to stage Hecke800): `800 = 20 · 40`,
`τ(40) = 8`, so the same source gives `16 < Re tr(T₃² | S₂(Γ₀(800)))`. -/
example : 16 < (LinearMap.trace ℂ (SH (Gamma0 800)) (heckeGamma0 800 3 ^ 2)).re :=
  gamma0_T3_sq_gt_of_20 800 ⟨40, by norm_num⟩ (by decide) (by decide)

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 16 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 640 3) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke640
