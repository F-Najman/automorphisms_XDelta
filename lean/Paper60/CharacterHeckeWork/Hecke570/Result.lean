import Paper60.CharacterHeckeWork.Hecke570.Source38
import Paper60.CharacterHeckeWork.Hecke600.Source30
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity
import Paper60.CharacterHeckeWork.Hecke1440.MultiSource

/-! # Stage Hecke570 (parent C09): `64 < Re tr(T₇² | S₂(Γ₀(570)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 570 = 2·3·5·19`, `ℓ = 7`, on
the **actual** space `S₂(Γ₀(570)) = SH (Gamma0 570)` with the actual operator
`HeckeInclusion.heckeGamma0 570 7`.

Proof: two divisor sources (cheaper than the full space at `95`).
* Source `38` (`Source38.lean`, new): `fPlus = EA + EB` and `fMinus = EA - EB` in `S₂(Γ₀(38))`
  with `T₇ fPlus = 3 fPlus`, `T₇ fMinus = -fMinus`, where
  `EA = η(2τ)³η(19τ)³/(η(τ)η(38τ))`, `EB = η(τ)³η(38τ)³/(η(2τ)η(19τ))` (Sturm bound 10).
* Source `30` (Hecke600, imported): `F30` with `T₇ F30 = -4 F30`.
* The eigenvalues `-4, 3, -1` are distinct, so the eigenspaces are independent
  (`Hecke1440.trace_sq_ge_sum_eigen`); inside each eigenspace the degeneracy images `V_d f`,
  `d ∣ N/M`, are independent because their leading exponents are strictly ordered
  (`Hecke720.card_le_finrank_eigen`); the Petersson complement contributes `≥ 0`.

`τ(570/30) = τ(19) = 2`, `τ(570/38) = τ(15) = 4`, so the trace is
`≥ 16·2 + 9·4 + 1·4 = 72 > 64 = (7+1)²`.  (Without `fMinus`: `32 + 36 = 68`, still `> 64`.)

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke570

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen)
open Paper60.CharacterHeckeWork.Hecke1440 (trace_sq_ge_sum_eigen trace_sq_ge_of_two_eigen)
open Paper60.CharacterHeckeWork.Hecke600 (F30 T7_F30_real F30_ne_zero)

noncomputable section

/-! ### Reusable for every level `N` with `38 ∣ N`, `7 ∤ N` -/

/-- **Source-38 bound at `ℓ = 7`.** For `38 ∣ N`, `7 ∤ N`:
`10 · τ(N/38) ≤ Re tr(T₇² | S₂(Γ₀(N)))` (eigenvalues `3` and `-1`), and the trace is real. -/
theorem gamma0_T7_sq_ge_of_38 (N : ℕ) [NeZero N] (h38 : 38 ∣ N) (h7 : ¬ 7 ∣ N) :
    10 * ((N / 38).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hp : Nat.Prime 7 := by norm_num
  obtain ⟨h, him⟩ := trace_sq_ge_of_two_eigen h38 h38 hp
    ((Nat.Prime.coprime_iff_not_dvd hp).mpr h7) fPlus_ne_zero fMinus_ne_zero T7_fPlus_real
    T7_fMinus_real (by norm_num)
  exact ⟨by linarith, him⟩

/-- **Sources 30 and 38 at `ℓ = 7`.** For `30 ∣ N`, `38 ∣ N`, `7 ∤ N`:
`16 · τ(N/30) + 9 · τ(N/38) + 1 · τ(N/38) ≤ Re tr(T₇² | S₂(Γ₀(N)))`, and the trace is real.
The three eigenvalues `-4, 3, -1` are distinct. -/
theorem gamma0_T7_sq_ge_of_30_38 (N : ℕ) [NeZero N] (h30 : 30 ∣ N) (h38 : 38 ∣ N)
    (h7 : ¬ 7 ∣ N) :
    16 * ((N / 30).divisors.card : ℝ) + 10 * ((N / 38).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).im = 0 := by
  have hp : Nat.Prime 7 := by norm_num
  have hpN : Nat.Coprime 7 N := (Nat.Prime.coprime_iff_not_dvd hp).mpr h7
  obtain ⟨hle, him⟩ := trace_sq_ge_sum_eigen (N := N) hpN ({-4, 3, -1} : Finset ℝ)
  rw [Finset.sum_insert (by norm_num), Finset.sum_insert (by norm_num),
    Finset.sum_singleton] at hle
  have c1 : ((N / 30).divisors.card : ℝ) ≤
      Module.finrank ℂ (eigenW N 7 (((-4 : ℝ)) : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen h30 hp hpN F30_ne_zero T7_F30_real
  have c2 : ((N / 38).divisors.card : ℝ) ≤
      Module.finrank ℂ (eigenW N 7 (((3 : ℝ)) : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen h38 hp hpN fPlus_ne_zero T7_fPlus_real
  have c3 : ((N / 38).divisors.card : ℝ) ≤
      Module.finrank ℂ (eigenW N 7 (((-1 : ℝ)) : ℂ)) := by
    exact_mod_cast card_le_finrank_eigen h38 hp hpN fMinus_ne_zero T7_fMinus_real
  refine ⟨?_, him⟩
  nlinarith

/-- **Sources 30 and 38: strict trace test at `ℓ = 7`.** -/
theorem gamma0_T7_sq_gt_of_30_38 (N : ℕ) [NeZero N]
    (h : 30 ∣ N ∧ 38 ∣ N ∧ ¬ 7 ∣ N ∧
      64 < 16 * (N / 30).divisors.card + 10 * (N / 38).divisors.card) :
    64 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 7 ^ 2)).re := by
  obtain ⟨h30, h38, h7, hτ⟩ := h
  have hle := (gamma0_T7_sq_ge_of_30_38 N h30 h38 h7).1
  have hτ' : (64 : ℝ) < 16 * ((N / 30).divisors.card : ℝ) + 10 * ((N / 38).divisors.card : ℝ) := by
    exact_mod_cast hτ
  linarith

/-! ### Level 570 -/

/-- `570 / 30 = 19` has the two divisors `1, 19`. -/
theorem card_divisors_570_30 : (570 / 30 : ℕ).divisors.card = 2 := by decide

/-- `570 / 38 = 15` has the four divisors `1, 3, 5, 15`. -/
theorem card_divisors_570_38 : (570 / 38 : ℕ).divisors.card = 4 := by decide

theorem dvd_30_570 : 30 ∣ 570 := ⟨19, by norm_num⟩

theorem dvd_38_570 : 38 ∣ 570 := ⟨15, by norm_num⟩

theorem not_seven_dvd_570 : ¬ 7 ∣ 570 := by decide

theorem coprime_seven_570 : Nat.Coprime 7 570 :=
  (Nat.Prime.coprime_iff_not_dvd (by norm_num)).mpr not_seven_dvd_570

/-- Partial lemma: the `(-4)`-eigenspace of `T₇` on `S₂(Γ₀(570))` has dimension `≥ 2`
(`F30(τ)`, `F30(19τ)`). -/
theorem two_le_finrank_eigen570_neg4 :
    2 ≤ Module.finrank ℂ (eigenW 570 7 (((-4 : ℝ)) : ℂ)) := by
  have h := card_le_finrank_eigen dvd_30_570 (by norm_num) coprime_seven_570 F30_ne_zero
    T7_F30_real
  rwa [card_divisors_570_30] at h

/-- Partial lemma: the `3`-eigenspace of `T₇` on `S₂(Γ₀(570))` has dimension `≥ 4`
(`fPlus(dτ)`, `d ∣ 15`). -/
theorem four_le_finrank_eigen570_three :
    4 ≤ Module.finrank ℂ (eigenW 570 7 (((3 : ℝ)) : ℂ)) := by
  have h := card_le_finrank_eigen dvd_38_570 (by norm_num) coprime_seven_570 fPlus_ne_zero
    T7_fPlus_real
  rwa [card_divisors_570_38] at h

/-- Partial lemma: the `(-1)`-eigenspace of `T₇` on `S₂(Γ₀(570))` has dimension `≥ 4`
(`fMinus(dτ)`, `d ∣ 15`). -/
theorem four_le_finrank_eigen570_neg1 :
    4 ≤ Module.finrank ℂ (eigenW 570 7 (((-1 : ℝ)) : ℂ)) := by
  have h := card_le_finrank_eigen dvd_38_570 (by norm_num) coprime_seven_570 fMinus_ne_zero
    T7_fMinus_real
  rwa [card_divisors_570_38] at h

/-- Partial lemma: source 30 alone gives `32 ≤ Re tr` (not enough by itself). -/
theorem source30_only :
    32 ≤ (LinearMap.trace ℂ (SH (Gamma0 570)) (heckeGamma0 570 7 ^ 2)).re := by
  have h := (Paper60.CharacterHeckeWork.Hecke720.trace_sq_ge_of_eigen dvd_30_570
    (by norm_num) coprime_seven_570 F30_ne_zero T7_F30_real).1
  rw [card_divisors_570_30] at h
  norm_num at h
  linarith

/-- Partial lemma: source 38 alone gives `40 ≤ Re tr` (not enough by itself). -/
theorem source38_only :
    40 ≤ (LinearMap.trace ℂ (SH (Gamma0 570)) (heckeGamma0 570 7 ^ 2)).re := by
  have h := (gamma0_T7_sq_ge_of_38 570 dvd_38_570 not_seven_dvd_570).1
  rw [card_divisors_570_38] at h
  norm_num at h
  linarith

/-- Partial lemma: sources 30 and `fPlus` only (two eigenvalues): `68 ≤ Re tr`. -/
theorem source30_fPlus :
    68 ≤ (LinearMap.trace ℂ (SH (Gamma0 570)) (heckeGamma0 570 7 ^ 2)).re := by
  have h := (trace_sq_ge_of_two_eigen dvd_30_570 dvd_38_570 (by norm_num) coprime_seven_570
    F30_ne_zero fPlus_ne_zero T7_F30_real T7_fPlus_real (by norm_num)).1
  rw [card_divisors_570_30, card_divisors_570_38] at h
  norm_num at h
  linarith

/-- Partial lemma: `72 ≤ Re tr(T₇² | S₂(Γ₀(570)))`, and the trace is real. -/
theorem result' :
    72 ≤ (LinearMap.trace ℂ (SH (Gamma0 570)) (heckeGamma0 570 7 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 570)) (heckeGamma0 570 7 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T7_sq_ge_of_30_38 570 dvd_30_570 dvd_38_570 not_seven_dvd_570
  rw [card_divisors_570_30, card_divisors_570_38] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke570).** `(7 + 1)² = 64 < Re tr(T₇² | S₂(Γ₀(570)))` for the actual space
and the actual Hecke operator `HeckeInclusion.heckeGamma0 570 7`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    64 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 570 7) ^ 2)).re :=
  gamma0_T7_sq_gt_of_30_38 570
    ⟨dvd_30_570, dvd_38_570, not_seven_dvd_570, by rw [card_divisors_570_30, card_divisors_570_38]; norm_num⟩

/-- **Corollary: every `X_Δ(570)`.** For every `Δ ≤ (ℤ/570)ˣ`, the paper's
`S₇ = tr(⟨7⟩⁻¹T₇² | S₂(Γ_Δ(570)))` satisfies `64 < Re S₇` and `Im S₇ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 570)ˣ) :
    64 < (LinearMap.trace ℂ (SDelta 570 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 570 Δ) (Paper60.gammaDelta_le_gamma0 570 Δ) 7
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 570 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 570 Δ) (Paper60.gammaDelta_le_gamma0 570 Δ) 7
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 570) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 570 Δ) (Paper60.gammaDelta_le_gamma0 570 Δ) (p := 7)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 64 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 570 7) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke570
