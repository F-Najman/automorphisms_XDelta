import Paper60.CharacterHeckeWork.Hecke784.Source14
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity
import Paper60.CharacterHeckeWork.Hecke6912.Reusable

/-! # Stage Hecke784 (parent C09): `16 < Re tr(T₃² | S₂(Γ₀(784)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 784 = 2⁴·7²`, `ℓ = 3`,
on the **actual** space `S₂(Γ₀(784)) = SH (Gamma0 784)` with the actual operator
`HeckeInclusion.heckeGamma0 784 3`.

Proof: oldforms from level 14.
* `E14 = η(τ)η(2τ)η(7τ)η(14τ) ∈ S₂(Γ₀(14))` is nonzero (`a₁ = 1`) and `T₃ E14 = -2 E14`
  (`Source14.lean`; Sturm bound `4` on `Γ₀(14)`, index `24`, kernel-checked).
* `Hecke720.trace_sq_ge_of_eigen` (reusable degeneracy multiplicity bound): the images
  `V_d E14 = E14(dτ)`, `d ∣ 784/14 = 56`, are linearly independent (strictly ordered leading
  exponents `q^d`), lie in the `-2`-eigenspace of `T₃` (since `3 ∤ 784`), and the Petersson
  complement contributes `≥ 0`.

`τ(56) = 8` (`d ∈ {1,2,4,7,8,14,28,56}`), so the trace is `≥ 4 · 8 = 32 > 16 = (3+1)²`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke784

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen trace_sq_ge_of_eigen)
open Paper60.CharacterHeckeWork.Hecke6912 (gamma0_Tp_sq_gt_of_eigen_int)

noncomputable section

/-! ### Reusable for every level `N` with `14 ∣ N`, `3 ∤ N` -/

/-- **Source-14 multiplicity bound at `ℓ = 3`.** For `14 ∣ N`, `3 ∤ N`:
`4 · τ(N/14) ≤ Re tr(T₃² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T3_sq_ge_of_14 (N : ℕ) [NeZero N] (h14 : 14 ∣ N) (h3 : ¬ 3 ∣ N) :
    4 * ((N / 14).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 3 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 3 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := trace_sq_ge_of_eigen h14 (p := 3) Nat.prime_three
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_three).mpr h3) E14_ne_zero T14_E14_real
  refine ⟨?_, him⟩
  norm_num at h
  linarith

/-- **Source-14 strict trace test at `ℓ = 3`.** For `14 ∣ N`, `3 ∤ N` and `τ(N/14) ≥ 5`:
`16 = (3+1)² < Re tr(T₃² | S₂(Γ₀(N)))`. -/
theorem gamma0_T3_sq_gt_of_14 (N : ℕ) [NeZero N] (h14 : 14 ∣ N) (h3 : ¬ 3 ∣ N)
    (h5 : 5 ≤ (N / 14).divisors.card) :
    16 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 3 ^ 2)).re := by
  have h := (gamma0_T3_sq_ge_of_14 N h14 h3).1
  have h5' : (5 : ℝ) ≤ ((N / 14).divisors.card : ℝ) := by exact_mod_cast h5
  linarith

/-- Cofactor form: for `N = 14 m` with `3 ∤ m` and `τ(m) ≥ 5`. -/
theorem gamma0_T3_sq_gt_of_14_mul (m : ℕ) [NeZero (14 * m)] (h3 : ¬ 3 ∣ m)
    (h5 : 5 ≤ m.divisors.card) :
    16 < (LinearMap.trace ℂ (SH (Gamma0 (14 * m))) (heckeGamma0 (14 * m) 3 ^ 2)).re := by
  refine gamma0_T3_sq_gt_of_14 (14 * m) (dvd_mul_right 14 m) ?_ ?_
  · intro h
    exact h3 ((Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 3 14)).mp h)
  · rwa [Nat.mul_div_cancel_left m (by norm_num)]

/-! ### Level 784 -/

/-- `784 / 14 = 56` has the eight divisors `1, 2, 4, 7, 8, 14, 28, 56`. -/
theorem card_divisors_784_14 : (784 / 14 : ℕ).divisors.card = 8 := by decide

theorem dvd_14_784 : 14 ∣ 784 := ⟨56, by norm_num⟩

theorem not_three_dvd_784 : ¬ 3 ∣ 784 := by decide

/-- Partial lemma: the `-2`-eigenspace of `T₃` on `S₂(Γ₀(784))` has dimension `≥ 8`
(the eight images `E14(dτ)`, `d ∣ 56`). -/
theorem eight_le_finrank_eigen784 : 8 ≤ Module.finrank ℂ (eigenW 784 3 (-2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 784) dvd_14_784 (p := 3) Nat.prime_three (by norm_num)
    E14_ne_zero T14_E14
  rwa [card_divisors_784_14] at h

/-- Partial lemma: `32 ≤ Re tr(T₃² | S₂(Γ₀(784)))`, and the trace is real. -/
theorem result' :
    32 ≤ (LinearMap.trace ℂ (SH (Gamma0 784)) (heckeGamma0 784 3 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 784)) (heckeGamma0 784 3 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T3_sq_ge_of_14 784 dvd_14_784 not_three_dvd_784
  rw [card_divisors_784_14] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- Cross-check through the source-agnostic strict test `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`.
The side condition `16 < 2² · τ(56) = 32` is checked by `decide`. -/
theorem result_via_generic :
    ((3 : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 784)) (heckeGamma0 784 3 ^ 2)).re :=
  gamma0_Tp_sq_gt_of_eigen_int (N := 784) dvd_14_784 (p := 3) Nat.prime_three (by norm_num)
    E14_ne_zero T14_E14_int (by decide)

/-- Cross-check through the cofactor form `gamma0_T3_sq_gt_of_14_mul 56`. -/
theorem result_via_mul :
    16 < (LinearMap.trace ℂ (SH (Gamma0 (14 * 56))) (heckeGamma0 (14 * 56) 3 ^ 2)).re :=
  gamma0_T3_sq_gt_of_14_mul 56 (by decide) (by decide)

/-- **Endpoint (stage Hecke784).** `(3 + 1)² = 16 < Re tr(T₃² | S₂(Γ₀(784)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 784 3`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    16 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 784 3) ^ 2)).re :=
  gamma0_T3_sq_gt_of_14 784 dvd_14_784 not_three_dvd_784
    (by rw [card_divisors_784_14]; norm_num)

/-- **Corollary: every `X_Δ(784)`.** For every `Δ ≤ (ℤ/784)ˣ`, the paper's
`S₃ = tr(⟨3⟩⁻¹T₃² | S₂(Γ_Δ(784)))` satisfies `16 < Re S₃` and `Im S₃ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 784)ˣ) :
    16 < (LinearMap.trace ℂ (SDelta 784 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 784 Δ) (Paper60.gammaDelta_le_gamma0 784 Δ) 3
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 784 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 784 Δ) (Paper60.gammaDelta_le_gamma0 784 Δ) 3
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 784) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 784 Δ) (Paper60.gammaDelta_le_gamma0 784 Δ) (p := 3)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 16 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 784 3) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke784
