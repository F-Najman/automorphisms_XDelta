import Paper60.CharacterHeckeWork.Hecke600.Result
import Paper60.CharacterHeckeWork.Hecke900.JointLead

/-! # Stage Hecke900 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(900)))`

This is the strict trace test of Proposition 4.1(a) at the residual level `N = 900 = 2²·3²·5²`
with `ℓ = 7`. It is stated on the **actual** space `S₂(Γ₀(900)) = SH (Gamma0 900)` with the actual
operator `HeckeInclusion.heckeGamma0 900 7`.

Proof: old forms from the level-30 form
`F30 = η(3τ)η(5τ)η(6τ)η(10τ) - η(τ)η(2τ)η(15τ)η(30τ)` (`Hecke600.Source30`).
* `T₇ F30 = -4 F30` on `S₂(Γ₀(30))` (`Hecke600.T7_F30`, Sturm bound 12, kernel-checked jets).
* `900/30 = 30` has `τ(30) = 8` divisors, so there are eight images `F30(dτ)`, `d ∣ 30`.
* They are linearly independent, because their leading exponents `q^d` are strictly ordered
  (`Hecke720.linearIndependent_V`).
* They lie in the `(-4)`-eigenspace of `T₇` on `S₂(Γ₀(900))` (`Hecke720.hecke_V`).
* The Petersson complement contributes `≥ 0` (`Hecke720.trace_sq_ge_of_eigen`).
* So the contribution is `16·8 = 128 > 64`.

In addition, the six images `E20(dτ)`, `d ∣ 45`, of `η(2τ)²η(10τ)²` (`T₇ = 2`, Hecke540)
lie in the `2`-eigenspace. Since `-4 ≠ 2`, the total is `≥ 128 + 24 = 152`
(`Hecke600.gamma0_T7_sq_ge_of_30_20`).

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke900

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen gamma0_T7_sq_ge_of_36
  E36_ne_zero T36_E36)
open Paper60.CharacterHeckeWork.Hecke640 (E20_ne_zero)
open Paper60.CharacterHeckeWork.Hecke540 (T7_E20 gamma0_T7_sq_ge_of_20 gamma0_T7_sq_ge_of_36_20)
open Paper60.CharacterHeckeWork.Hecke600 (F30_ne_zero T7_F30 gamma0_T7_sq_ge_of_30
  gamma0_T7_sq_gt_of_30 gamma0_T7_sq_ge_of_30_20)

noncomputable section

/-! ### Level-900 arithmetic (kernel `decide`) -/

/-- `900 / 30 = 30` has the eight divisors `1, 2, 3, 5, 6, 10, 15, 30`. -/
theorem card_divisors_900_30 : (900 / 30 : ℕ).divisors.card = 8 := by decide

/-- `900 / 20 = 45` has the six divisors `1, 3, 5, 9, 15, 45`. -/
theorem card_divisors_900_20 : (900 / 20 : ℕ).divisors.card = 6 := by decide

/-- `900 / 36 = 25` has the three divisors `1, 5, 25`. -/
theorem card_divisors_900_36 : (900 / 36 : ℕ).divisors.card = 3 := by decide

theorem dvd_30_900 : 30 ∣ 900 := ⟨30, by norm_num⟩
theorem dvd_20_900 : 20 ∣ 900 := ⟨45, by norm_num⟩
theorem dvd_36_900 : 36 ∣ 900 := ⟨25, by norm_num⟩
theorem not_seven_dvd_900 : ¬ 7 ∣ 900 := by decide

/-! ### Partial lemmas (recorded separately) -/

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(900))` has dimension `≥ 8`
(the images `F30(dτ)`, `d ∣ 30`). -/
theorem eight_le_finrank_eigen900_neg4 : 8 ≤ Module.finrank ℂ (eigenW 900 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 900) dvd_30_900 (p := 7) (by norm_num) (by norm_num)
    F30_ne_zero T7_F30
  rw [card_divisors_900_30] at h
  simpa using h

/-- Partial lemma: the `2`-eigenspace of `T₇` on `S₂(Γ₀(900))` has dimension `≥ 6`
(the images `E20(dτ)`, `d ∣ 45`). -/
theorem six_le_finrank_eigen900_two : 6 ≤ Module.finrank ℂ (eigenW 900 7 (2 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 900) dvd_20_900 (p := 7) (by norm_num) (by norm_num)
    E20_ne_zero T7_E20
  rw [card_divisors_900_20] at h
  simpa using h

/-- Partial lemma: via `E36 = η(6τ)⁴` alone, the `-4`-eigenspace has dimension `≥ 3`. -/
theorem three_le_finrank_eigen900_neg4_of_36 :
    3 ≤ Module.finrank ℂ (eigenW 900 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen (N := 900) dvd_36_900 (p := 7) (by norm_num) (by norm_num)
    E36_ne_zero T36_E36
  rw [card_divisors_900_36] at h
  simpa using h

/-- Partial lemma (source 30 alone): `128 ≤ Re tr(T₇² | S₂(Γ₀(900)))`; already strict. -/
theorem source30_only :
    128 ≤ (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_30 900 dvd_30_900 not_seven_dvd_900).1
  rw [card_divisors_900_30] at h
  norm_num at h
  linarith

/-- Partial lemma (source 20 alone): `24 ≤ Re tr(T₇² | S₂(Γ₀(900)))` (not enough). -/
theorem source20_only :
    24 ≤ (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_20 900 dvd_20_900 not_seven_dvd_900).1
  rw [card_divisors_900_20] at h
  norm_num at h
  linarith

/-- Partial lemma (source 36 alone): `48 ≤ Re tr(T₇² | S₂(Γ₀(900)))` (not enough). -/
theorem source36_only :
    48 ≤ (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_36 900 dvd_36_900 not_seven_dvd_900).1
  rw [card_divisors_900_36] at h
  norm_num at h
  linarith

/-- Partial lemma (sources 36 and 20, Hecke540's route): `72 ≤ Re tr(T₇² | S₂(Γ₀(900)))`. -/
theorem source36_20 :
    72 ≤ (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_36_20 900 dvd_36_900 dvd_20_900 not_seven_dvd_900).1
  rw [card_divisors_900_36, card_divisors_900_20] at h
  norm_num at h
  linarith

/-- Partial lemma: `152 ≤ Re tr(T₇² | S₂(Γ₀(900)))`, and the trace is real
(sources 30 and 20, distinct eigenvalues `-4 ≠ 2`). -/
theorem result' :
    152 ≤ (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_30_20 900 dvd_30_900 dvd_20_900 not_seven_dvd_900
  rw [card_divisors_900_30, card_divisors_900_20] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-! ### Joint independence across sources 30 and 36 (same eigenvalue `-4`) -/

/-- `F30 = q - q² + …` has leading exponent `1` (kernel jets). -/
theorem hasLead_F30 : HasLead Hecke600.F30 1 := by
  refine ⟨by rw [Hecke600.coeff_one_F30]; exact one_ne_zero, fun m hm ↦ ?_⟩
  obtain rfl : m = 0 := by omega
  rw [Hecke600.coeff_F30 (by norm_num),
    show Hecke600.jetA.getD 0 0 - Hecke600.jetB.getD 0 0 = 0 by decide +kernel]
  simp

/-- `E36 = η(6τ)⁴ = q - 4q⁷ + …` has leading exponent `1` (kernel jet). -/
theorem hasLead_E36 : HasLead Hecke720.E36 1 := by
  refine ⟨by rw [Hecke720.coeff_one_E36]; exact one_ne_zero, fun m hm ↦ ?_⟩
  obtain rfl : m = 0 := by omega
  rw [Hecke720.coeff_E36 (by norm_num), show Hecke720.jet36.getD 0 0 = 0 by decide +kernel]
  simp

/-- **Reusable three-source bound at `ℓ = 7`.** For `30, 36, 20 ∣ N` and `7 ∤ N`:
the `F30(dτ)` (`d ∣ N/30`) and the `E36(eτ)` with `e ∣ N/36`, `e ∤ N/30` lie in the `(-4)`-eigenspace
and are jointly independent (distinct leading exponents). The `E20(dτ)` lie in the `2`-eigenspace.
Hence `16·(τ(N/30) + #(div(N/36) \ div(N/30))) + 4·τ(N/20) ≤ Re tr(T₇² | S₂(Γ₀(N)))`, and the
trace is real. -/
theorem gamma0_T7_sq_ge_of_30_36_20 (N : ℕ) [NeZero N] (h30 : 30 ∣ N) (h36 : 36 ∣ N)
    (h20 : 20 ∣ N) (h7 : ¬ 7 ∣ N) :
    16 * (((N / 30).divisors.card + ((N / 36).divisors \ (N / 30).divisors).card : ℕ) : ℝ) +
        4 * ((N / 20).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hpN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr h7
  obtain ⟨hle, him⟩ := Hecke1440.trace_sq_ge_sum_eigen (N := N) (p := 7) hpN {(-4 : ℝ), 2}
  rw [Finset.sum_pair (by norm_num)] at hle
  have c₁ : (((N / 30).divisors.card + ((N / 36).divisors \ (N / 30).divisors).card : ℕ) : ℝ) ≤
      (Module.finrank ℂ (eigenW N 7 (((-4 : ℝ)) : ℂ)) : ℝ) := by
    exact_mod_cast card_le_finrank_eigen_two_same h30 h36 (p := 7) (by norm_num) hpN
      hasLead_F30 hasLead_E36 Hecke600.T7_F30_real Hecke720.T36_E36_real
  have c₂ : ((N / 20).divisors.card : ℝ) ≤
      (Module.finrank ℂ (eigenW N 7 (((2 : ℝ)) : ℂ)) : ℝ) := by
    exact_mod_cast card_le_finrank_eigen h20 (p := 7) (by norm_num) hpN E20_ne_zero
      Hecke540.T7_E20_real
  have e₁ : ((-4 : ℝ)) ^ 2 = 16 := by norm_num
  have e₂ : ((2 : ℝ)) ^ 2 = 4 := by norm_num
  rw [e₁, e₂] at hle
  refine ⟨le_trans ?_ hle, him⟩
  linarith

/-- `div(25) \ div(30) = {25}`. -/
theorem card_sdiff_900 :
    ((900 / 36 : ℕ).divisors \ (900 / 30 : ℕ).divisors).card = 1 := by decide

/-- Partial lemma: the `-4`-eigenspace of `T₇` on `S₂(Γ₀(900))` has dimension `≥ 9`
(the eight `F30(dτ)`, `d ∣ 30`, and `E36(25τ)`; leading exponents `1,2,3,5,6,10,15,30,25`). -/
theorem nine_le_finrank_eigen900_neg4 : 9 ≤ Module.finrank ℂ (eigenW 900 7 (-4 : ℂ)) := by
  have h := card_le_finrank_eigen_two_same (N := 900) dvd_30_900 dvd_36_900 (p := 7)
    (by norm_num) (by norm_num) hasLead_F30 hasLead_E36 T7_F30 T36_E36
  rw [card_divisors_900_30, card_sdiff_900] at h
  simpa using h

/-- Partial lemma: `168 ≤ Re tr(T₇² | S₂(Γ₀(900)))`, and the trace is real
(`16·(8 + 1) + 4·6`; sources 30, 36 jointly and 20). -/
theorem result'' :
    168 ≤ (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 900)) (heckeGamma0 900 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_30_36_20 900 dvd_30_900 dvd_36_900 dvd_20_900
    not_seven_dvd_900
  rw [card_divisors_900_30, card_sdiff_900, card_divisors_900_20] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-! ### Endpoint -/

/-- **Endpoint (stage Hecke900).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(900)))` for the actual
space and the actual Hecke operator `HeckeInclusion.heckeGamma0 900 7`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    64 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 900 7) ^ 2)).re :=
  gamma0_T7_sq_gt_of_30 900 ⟨dvd_30_900, not_seven_dvd_900, by decide⟩

/-- **Corollary: every `X_Δ(900)`.** For every `Δ ≤ (ℤ/900)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(900)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 900)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 900 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 900 Δ) (Paper60.gammaDelta_le_gamma0 900 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 900 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 900 Δ) (Paper60.gammaDelta_le_gamma0 900 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 900) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 900 Δ) (Paper60.gammaDelta_le_gamma0 900 Δ) (p := 7)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 900 7) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke900
