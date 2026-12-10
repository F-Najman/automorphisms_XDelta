import Paper60.CharacterHeckeWork.Hecke972.Source27
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity
import Paper60.CharacterHeckeWork.Hecke6912.Reusable

/-! # Stage Hecke972 (parent C09): `196 < Re tr(T₁₃² | S₂(Γ₀(972)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 972 = 2²·3⁵`, `ℓ = 13`,
on the **actual** space `S₂(Γ₀(972)) = SH (Gamma0 972)` with the actual operator
`HeckeInclusion.heckeGamma0 972 13`.

Proof: oldforms from level 27.
* `E27 = η(3τ)²η(9τ)² ∈ S₂(Γ₀(27))` is nonzero (`a₁ = 1`) and `T₁₃ E27 = 5 E27`
  (`Source27.lean`; Sturm bound `6` on `Γ₀(27)`, index `36`, kernel-checked).
* `Hecke720.trace_sq_ge_of_eigen` (reusable degeneracy multiplicity bound) takes it from there.
  The images `V_d E27 = E27(dτ)` for `d ∣ 972/27 = 36` are linearly independent, because
  their leading exponents `q^d` are strictly ordered. They lie in the `5`-eigenspace of `T₁₃`,
  since `13 ∤ 972`. The Petersson complement contributes `≥ 0`.

`τ(36) = 9`, so the trace is `≥ 25 · 9 = 225 > 196 = (13+1)²`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke972

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen trace_sq_ge_of_eigen)
open Paper60.CharacterHeckeWork.Hecke6912 (gamma0_Tp_sq_gt_of_eigen_int)

noncomputable section

/-! ### Reusable for every level `N` with `27 ∣ N`, `13 ∤ N` -/

/-- **Source-27 multiplicity bound at `ℓ = 13`.** For `27 ∣ N`, `13 ∤ N`:
`25 · τ(N/27) ≤ Re tr(T₁₃² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T13_sq_ge_of_27 (N : ℕ) [NeZero N] (h27 : 27 ∣ N) (h13 : ¬ 13 ∣ N) :
    25 * ((N / 27).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).im = 0 := by
  have hp : Nat.Prime 13 := by norm_num
  obtain ⟨h, him⟩ := trace_sq_ge_of_eigen h27 (p := 13) hp
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr h13) E27_ne_zero T27_E27_real
  refine ⟨?_, him⟩
  norm_num at h
  linarith

/-- **Source-27 strict trace test at `ℓ = 13`.** For `27 ∣ N`, `13 ∤ N` and `τ(N/27) ≥ 8`:
`196 = (13+1)² < Re tr(T₁₃² | S₂(Γ₀(N)))`. -/
theorem gamma0_T13_sq_gt_of_27 (N : ℕ) [NeZero N] (h27 : 27 ∣ N) (h13 : ¬ 13 ∣ N)
    (h8 : 8 ≤ (N / 27).divisors.card) :
    196 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 13 ^ 2)).re := by
  have h := (gamma0_T13_sq_ge_of_27 N h27 h13).1
  have h8' : (8 : ℝ) ≤ ((N / 27).divisors.card : ℝ) := by exact_mod_cast h8
  linarith

/-- Cofactor form: for `13 ∤ m` and `τ(m) ≥ 8`, `196 < Re tr(T₁₃² | S₂(Γ₀(27 m)))`. -/
theorem gamma0_T13_sq_gt_of_27_mul (m : ℕ) [NeZero (27 * m)] (h13 : ¬ 13 ∣ m)
    (h8 : 8 ≤ m.divisors.card) :
    196 < (LinearMap.trace ℂ (SH (Gamma0 (27 * m))) (heckeGamma0 (27 * m) 13 ^ 2)).re := by
  have hm : 27 * m / 27 = m := by omega
  refine gamma0_T13_sq_gt_of_27 (27 * m) (dvd_mul_right 27 m) ?_ (by rwa [hm])
  intro h
  exact h13 ((Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 13 27)).mp h)

/-! ### Level 972 -/

/-- `972 / 27 = 36 = 2²·3²` has the nine divisors `1,2,3,4,6,9,12,18,36`. -/
theorem card_divisors_972_27 : (972 / 27 : ℕ).divisors.card = 9 := by decide

theorem dvd_27_972 : 27 ∣ 972 := ⟨36, by norm_num⟩

theorem not_thirteen_dvd_972 : ¬ 13 ∣ 972 := by decide

/-- Partial lemma: the `5`-eigenspace of `T₁₃` on `S₂(Γ₀(972))` has dimension `≥ 9`
(the nine images `E27(dτ)`, `d ∣ 36`). -/
theorem nine_le_finrank_eigen972 : 9 ≤ Module.finrank ℂ (eigenW 972 13 (5 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 972) dvd_27_972 (p := 13) (by norm_num) (by norm_num)
    E27_ne_zero T27_E27
  rwa [card_divisors_972_27] at h

/-- Partial lemma: `225 ≤ Re tr(T₁₃² | S₂(Γ₀(972)))`, and the trace is real. -/
theorem result' :
    225 ≤ (LinearMap.trace ℂ (SH (Gamma0 972)) (heckeGamma0 972 13 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 972)) (heckeGamma0 972 13 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T13_sq_ge_of_27 972 dvd_27_972 not_thirteen_dvd_972
  rw [card_divisors_972_27] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- Cross-check through the source-agnostic strict test `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`.
The side condition `196 < 5² · τ(36) = 225` is checked by `decide`. -/
theorem result_via_generic :
    ((13 : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 972)) (heckeGamma0 972 13 ^ 2)).re :=
  gamma0_Tp_sq_gt_of_eigen_int (N := 972) dvd_27_972 (p := 13) (by norm_num) (by norm_num)
    E27_ne_zero T27_E27_int (by decide)

/-- Cross-check through the cofactor form `gamma0_T13_sq_gt_of_27_mul 36`. -/
theorem result_via_mul :
    196 < (LinearMap.trace ℂ (SH (Gamma0 (27 * 36))) (heckeGamma0 (27 * 36) 13 ^ 2)).re :=
  gamma0_T13_sq_gt_of_27_mul 36 (by decide) (by decide)

/-- **Endpoint (stage Hecke972).** `(13 + 1)² = 196 < Re tr(T₁₃² | S₂(Γ₀(972)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 972 13`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    196 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 972 13) ^ 2)).re :=
  gamma0_T13_sq_gt_of_27 972 dvd_27_972 not_thirteen_dvd_972
    (by rw [card_divisors_972_27]; norm_num)

/-- **Corollary: every `X_Δ(972)`.** For every `Δ ≤ (ℤ/972)ˣ`, the paper's
`S₁₃ = tr(⟨13⟩⁻¹T₁₃² | S₂(Γ_Δ(972)))` satisfies `196 < Re S₁₃` and `Im S₁₃ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 972)ˣ) :
    196 < (LinearMap.trace ℂ (SDelta 972 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 972 Δ) (Paper60.gammaDelta_le_gamma0 972 Δ) 13
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 972 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 972 Δ) (Paper60.gammaDelta_le_gamma0 972 Δ) 13
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 972) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 972 Δ) (Paper60.gammaDelta_le_gamma0 972 Δ) (p := 13)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 196 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 972 13) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke972
