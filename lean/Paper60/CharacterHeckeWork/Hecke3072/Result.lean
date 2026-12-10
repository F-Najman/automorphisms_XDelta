import Paper60.CharacterHeckeWork.Hecke3072.Source32
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity
import Paper60.CharacterHeckeWork.Hecke6912.Reusable

/-! # Stage Hecke3072 (parent C09): `36 < Re tr(T₅² | S₂(Γ₀(3072)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 3072 = 2¹⁰·3`, `ℓ = 5`,
on the **actual** space `S₂(Γ₀(3072)) = SH (Gamma0 3072)` with the actual operator
`HeckeInclusion.heckeGamma0 3072 5`.

Proof: oldforms from level 32.
* `E32 = η(4τ)²η(8τ)² ∈ S₂(Γ₀(32))` is nonzero (`a₁ = 1`) and `T₅ E32 = -2 E32`
  (`Source32.lean`; Sturm bound `8` on `Γ₀(32)`, index `48`, kernel-checked).
* `Hecke720.trace_sq_ge_of_eigen` (reusable degeneracy multiplicity bound) takes it from there.
  The images `V_d E32 = E32(dτ)` for `d ∣ 3072/32 = 96` are linearly independent, because
  their leading exponents `q^d` are strictly ordered. They lie in the `-2`-eigenspace of `T₅`,
  since `5 ∤ 3072`. The Petersson complement contributes `≥ 0`.

`τ(96) = 12`, so the trace is `≥ 4 · 12 = 48 > 36 = (5+1)²`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke3072

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen trace_sq_ge_of_eigen)
open Paper60.CharacterHeckeWork.Hecke6912 (gamma0_Tp_sq_gt_of_eigen_int)

noncomputable section

/-! ### Reusable for every level `N` with `32 ∣ N`, `5 ∤ N` -/

/-- **Source-32 multiplicity bound at `ℓ = 5`.** For `32 ∣ N`, `5 ∤ N`:
`4 · τ(N/32) ≤ Re tr(T₅² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T5_sq_ge_of_32 (N : ℕ) [NeZero N] (h32 : 32 ∣ N) (h5 : ¬ 5 ∣ N) :
    4 * ((N / 32).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 5 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 5 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := trace_sq_ge_of_eigen h32 (p := 5) Nat.prime_five
    ((Nat.Prime.coprime_iff_not_dvd Nat.prime_five).mpr h5) E32_ne_zero T32_E32_real
  refine ⟨?_, him⟩
  norm_num at h
  linarith

/-- **Source-32 strict trace test at `ℓ = 5`.** For `32 ∣ N`, `5 ∤ N` and `τ(N/32) ≥ 10`:
`36 = (5+1)² < Re tr(T₅² | S₂(Γ₀(N)))`. -/
theorem gamma0_T5_sq_gt_of_32 (N : ℕ) [NeZero N] (h32 : 32 ∣ N) (h5 : ¬ 5 ∣ N)
    (h10 : 10 ≤ (N / 32).divisors.card) :
    36 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 5 ^ 2)).re := by
  have h := (gamma0_T5_sq_ge_of_32 N h32 h5).1
  have h10' : (10 : ℝ) ≤ ((N / 32).divisors.card : ℝ) := by exact_mod_cast h10
  linarith

/-- Cofactor form: for `5 ∤ m` and `τ(m) ≥ 10`, `36 < Re tr(T₅² | S₂(Γ₀(32 m)))`. -/
theorem gamma0_T5_sq_gt_of_32_mul (m : ℕ) [NeZero (32 * m)] (h5 : ¬ 5 ∣ m)
    (h10 : 10 ≤ m.divisors.card) :
    36 < (LinearMap.trace ℂ (SH (Gamma0 (32 * m))) (heckeGamma0 (32 * m) 5 ^ 2)).re := by
  have hm : 32 * m / 32 = m := by omega
  refine gamma0_T5_sq_gt_of_32 (32 * m) (dvd_mul_right 32 m) ?_ (by rwa [hm])
  intro h
  exact h5 ((Nat.Coprime.dvd_mul_left (by norm_num : Nat.Coprime 5 32)).mp h)

/-! ### Level 3072 -/

/-- `3072 / 32 = 96 = 2⁵·3` has the twelve divisors `1,2,3,4,6,8,12,16,24,32,48,96`. -/
theorem card_divisors_3072_32 : (3072 / 32 : ℕ).divisors.card = 12 := by decide

theorem dvd_32_3072 : 32 ∣ 3072 := ⟨96, by norm_num⟩

theorem not_five_dvd_3072 : ¬ 5 ∣ 3072 := by decide

/-- Partial lemma: the `-2`-eigenspace of `T₅` on `S₂(Γ₀(3072))` has dimension `≥ 12`
(the twelve images `E32(dτ)`, `d ∣ 96`). -/
theorem twelve_le_finrank_eigen3072 : 12 ≤ Module.finrank ℂ (eigenW 3072 5 (-2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 3072) dvd_32_3072 (p := 5) Nat.prime_five (by norm_num)
    E32_ne_zero T32_E32
  rwa [card_divisors_3072_32] at h

/-- Partial lemma: `48 ≤ Re tr(T₅² | S₂(Γ₀(3072)))`, and the trace is real. -/
theorem result' :
    48 ≤ (LinearMap.trace ℂ (SH (Gamma0 3072)) (heckeGamma0 3072 5 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 3072)) (heckeGamma0 3072 5 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T5_sq_ge_of_32 3072 dvd_32_3072 not_five_dvd_3072
  rw [card_divisors_3072_32] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- Cross-check through the source-agnostic strict test `Hecke6912.gamma0_Tp_sq_gt_of_eigen_int`.
The side condition `36 < 2² · τ(96) = 48` is checked by `decide`. -/
theorem result_via_generic :
    ((5 : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 3072)) (heckeGamma0 3072 5 ^ 2)).re :=
  gamma0_Tp_sq_gt_of_eigen_int (N := 3072) dvd_32_3072 (p := 5) Nat.prime_five (by norm_num)
    E32_ne_zero T32_E32_int (by decide)

/-- Cross-check through the cofactor form `gamma0_T5_sq_gt_of_32_mul 96`. -/
theorem result_via_mul :
    36 < (LinearMap.trace ℂ (SH (Gamma0 (32 * 96))) (heckeGamma0 (32 * 96) 5 ^ 2)).re :=
  gamma0_T5_sq_gt_of_32_mul 96 (by decide) (by decide)

/-- **Endpoint (stage Hecke3072).** `(5 + 1)² = 36 < Re tr(T₅² | S₂(Γ₀(3072)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 3072 5`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    36 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 3072 5) ^ 2)).re :=
  gamma0_T5_sq_gt_of_32 3072 dvd_32_3072 not_five_dvd_3072
    (by rw [card_divisors_3072_32]; norm_num)

/-- **Corollary: every `X_Δ(3072)`.** For every `Δ ≤ (ℤ/3072)ˣ`, the paper's
`S₅ = tr(⟨5⟩⁻¹T₅² | S₂(Γ_Δ(3072)))` satisfies `36 < Re S₅` and `Im S₅ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 3072)ˣ) :
    36 < (LinearMap.trace ℂ (SDelta 3072 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 3072 Δ) (Paper60.gammaDelta_le_gamma0 3072 Δ) 5
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 3072 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 3072 Δ) (Paper60.gammaDelta_le_gamma0 3072 Δ) 5
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 3072) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 3072 Δ) (Paper60.gammaDelta_le_gamma0 3072 Δ) (p := 5)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 36 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 3072 5) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke3072
