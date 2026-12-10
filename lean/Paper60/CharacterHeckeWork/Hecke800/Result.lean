import Paper60.CharacterHeckeWork.Hecke640.Result

/-! # Stage Hecke800 (parent C09): `16 < Re tr(T₃² | S₂(Γ₀(800)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 800 = 2⁵·5²`, `ℓ = 3`,
on the **actual** space `S₂(Γ₀(800)) = SH (Gamma0 800)` with the actual operator
`HeckeInclusion.heckeGamma0 800 3`.

Proof: oldforms from level 20, entirely by import from the completed stage Hecke640.
* `Hecke640.E20 = η(2τ)²η(10τ)² ∈ S₂(Γ₀(20))`, `a₁ = 1`, `T₃ E20 = -2 E20`
  (`Hecke640/Source20.lean`, Sturm bound `6`, kernel-checked).
* `Hecke720.card_le_finrank_eigen` / `trace_sq_ge_of_eigen`: the degeneracy images `E20(dτ)`,
  `d ∣ 800/20 = 40`, are linearly independent (strictly ordered leading exponents `q^d`), lie in
  the `-2`-eigenspace of `T₃` (`3 ∤ 800`), and the Petersson complement contributes `≥ 0`.

`τ(40) = 8` (`d ∈ {1,2,4,5,8,10,20,40}`), so the trace is `≥ 4 · 8 = 32 > 16 = (3+1)²`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke800

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke640 (E20 E20_ne_zero T20_E20 T20_E20_int
  gamma0_T3_sq_ge_of_20 gamma0_T3_sq_gt_of_20)
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen)
open Paper60.CharacterHeckeWork.Hecke6912 (gamma0_Tp_sq_gt_of_eigen_int)

noncomputable section

/-! ### Reusable: source 20 at `ℓ = 3` for `N = 20·m` -/

/-- **Reusable.** For `N = 20 · m` with `3 ∤ m` and `τ(m) ≥ 5`:
`16 < Re tr(T₃² | S₂(Γ₀(20 m)))`. A thin wrapper of `Hecke640.gamma0_T3_sq_gt_of_20` stated in
terms of the cofactor `m`, so later levels only discharge `decide` side goals on `m`. -/
theorem gamma0_T3_sq_gt_of_20_mul (m : ℕ) [NeZero (20 * m)] (h3 : ¬ 3 ∣ m)
    (h5 : 5 ≤ m.divisors.card) :
    16 < (LinearMap.trace ℂ (SH (Gamma0 (20 * m))) (heckeGamma0 (20 * m) 3 ^ 2)).re := by
  have hm : 20 * m / 20 = m := by omega
  refine gamma0_T3_sq_gt_of_20 (20 * m) (dvd_mul_right 20 m) ?_ (by rw [hm]; exact h5)
  intro h
  exact h3 ((Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 3 20)).mp h)

/-! ### Level 800 -/

/-- `800 / 20 = 40` has the eight divisors `1, 2, 4, 5, 8, 10, 20, 40`. -/
theorem card_divisors_800_20 : (800 / 20 : ℕ).divisors.card = 8 := by decide

theorem dvd_20_800 : 20 ∣ 800 := ⟨40, by norm_num⟩

theorem not_three_dvd_800 : ¬ 3 ∣ 800 := by decide

/-- Partial lemma: the `-2`-eigenspace of `T₃` on `S₂(Γ₀(800))` has dimension `≥ 8`
(the eight images `E20(dτ)`, `d ∣ 40`). -/
theorem eight_le_finrank_eigen800 : 8 ≤ Module.finrank ℂ (eigenW 800 3 (-2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 800) dvd_20_800 (p := 3) Nat.prime_three (by norm_num)
    E20_ne_zero T20_E20
  rwa [card_divisors_800_20] at h

/-- Partial lemma: `32 ≤ Re tr(T₃² | S₂(Γ₀(800)))`, and the trace is real. -/
theorem result' :
    32 ≤ (LinearMap.trace ℂ (SH (Gamma0 800)) (heckeGamma0 800 3 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 800)) (heckeGamma0 800 3 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T3_sq_ge_of_20 800 dvd_20_800 not_three_dvd_800
  rw [card_divisors_800_20] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- Cross-check through the source-agnostic strict test `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`
(side condition `16 < 2² · τ(40) = 32` by `decide`). -/
theorem result_via_generic :
    ((3 : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 800)) (heckeGamma0 800 3 ^ 2)).re :=
  gamma0_Tp_sq_gt_of_eigen_int (N := 800) dvd_20_800 (p := 3) Nat.prime_three (by norm_num)
    E20_ne_zero T20_E20_int (by decide)

/-- Cross-check through the reusable cofactor form `gamma0_T3_sq_gt_of_20_mul` with `m = 40`. -/
theorem result_via_mul :
    16 < (LinearMap.trace ℂ (SH (Gamma0 (20 * 40))) (heckeGamma0 (20 * 40) 3 ^ 2)).re :=
  gamma0_T3_sq_gt_of_20_mul 40 (by decide) (by decide)

/-- **Endpoint (stage Hecke800).** `(3 + 1)² = 16 < Re tr(T₃² | S₂(Γ₀(800)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 800 3`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    16 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 800 3) ^ 2)).re :=
  gamma0_T3_sq_gt_of_20 800 dvd_20_800 not_three_dvd_800
    (by rw [card_divisors_800_20]; norm_num)

/-- **Corollary: every `X_Δ(800)`.** For every `Δ ≤ (ℤ/800)ˣ`, the paper's
`S₃ = tr(⟨3⟩⁻¹T₃² | S₂(Γ_Δ(800)))` satisfies `16 < Re S₃` and `Im S₃ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 800)ˣ) :
    16 < (LinearMap.trace ℂ (SDelta 800 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 800 Δ) (Paper60.gammaDelta_le_gamma0 800 Δ) 3
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 800 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 800 Δ) (Paper60.gammaDelta_le_gamma0 800 Δ) 3
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 800) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 800 Δ) (Paper60.gammaDelta_le_gamma0 800 Δ) (p := 3)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 16 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 800 3) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke800
