import Paper60.CharacterHeckeWork.Hecke567.Source81
import Paper60.CharacterHeckeWork.Hecke720.Multiplicity
import Paper60.CharacterHeckeWork.Hecke1440.MultiSource

/-! # Stage Hecke567 (parent C09): `9 < Re tr(T₂² | S₂(Γ₀(567)))`

The strict trace test of Proposition 4.1(a) at the residual level `N = 567 = 3⁴·7`, `ℓ = 2`, on
the **actual** space `S₂(Γ₀(567)) = SH (Gamma0 567)` with the actual operator
`HeckeInclusion.heckeGamma0 567 2`.

Proof: a certified `T₂`-stable plane at the divisor level `81` (cheaper than source `189`).
* `Source81.lean`: `EA = η(9τ)⁶/(η(3τ)η(27τ))`, `EC = η(3τ)η(9τ)²η(27τ)` in `S₂(Γ₀(81))` with
  `T₂ EA = 3 EC`, `T₂ EC = EA` (Sturm bound 18, kernel-checked). So `EA ± √3·EC` are nonzero
  `T₂`-eigenforms with eigenvalues `±√3`.
* `trace_sq_ge_of_plane` (reusable, any `M ∣ N`, any prime `p ∤ N`): such a plane contributes
  `2c · τ(N/M)` to `Re tr(Tₚ² | S₂(Γ₀(N)))`. It applies `Hecke1440.trace_sq_ge_of_two_eigen` to the
  eigenvalues `±√c`. The degeneracy images are independent because their leading exponents are
  strictly ordered, eigenspaces for distinct eigenvalues are independent, and the Petersson
  complement contributes `≥ 0`.

`τ(567/81) = τ(7) = 2`, so the trace is `≥ 2·3·2 = 12 > 9 = (2+1)²`.

The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke567

open PowerSeries
open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti TauCeti.ModularForm HeckeRing.GL2
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.Hecke720 (eigenW card_le_finrank_eigen)
open Paper60.CharacterHeckeWork.Hecke1440 (trace_sq_ge_of_two_eigen)
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin coeffLin_apply)

noncomputable section

/-! ### Reusable: a `Tₚ`-stable plane with `Tₚ² = c > 0` -/

section Plane

variable {M N : ℕ} [NeZero M] [NeZero N]

/-- If `Tₚ F = c G` and `Tₚ G = F` with `c > 0`, then `F ± √c·G` are `Tₚ`-eigenvectors with
eigenvalues `±√c`. -/
theorem plane_eigen {p : ℕ} [NeZero p] {F G : SH (Gamma0 M)} {c : ℝ} (hc : 0 ≤ c)
    (hF : heckeGamma0 M p F = (c : ℂ) • G) (hG : heckeGamma0 M p G = F) :
    heckeGamma0 M p (F + ((Real.sqrt c : ℝ) : ℂ) • G) =
        ((Real.sqrt c : ℝ) : ℂ) • (F + ((Real.sqrt c : ℝ) : ℂ) • G) ∧
      heckeGamma0 M p (F - ((Real.sqrt c : ℝ) : ℂ) • G) =
        ((-Real.sqrt c : ℝ) : ℂ) • (F - ((Real.sqrt c : ℝ) : ℂ) • G) := by
  have hs : ((Real.sqrt c : ℝ) : ℂ) * ((Real.sqrt c : ℝ) : ℂ) = (c : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hc]
  constructor
  · rw [map_add, map_smul, hF, hG, smul_add, smul_smul, hs, add_comm]
  · rw [map_sub, map_smul, hF, hG, Complex.ofReal_neg, smul_sub, smul_smul, neg_mul, hs]
    module

/-- **Reusable plane bound.** Let `M ∣ N`, `p ∤ N` prime, and `F, G ∈ S₂(Γ₀(M))` with
`Tₚ F = c G`, `Tₚ G = F`, `c > 0`, and some coefficient `a_m(F) ≠ 0 = a_m(G)`. Then
`2c · τ(N/M) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem trace_sq_ge_of_plane (hMN : M ∣ N) {p : ℕ} [NeZero p] (hp : p.Prime)
    (hpN : p.Coprime N) {F G : SH (Gamma0 M)} {c : ℝ} (hc : 0 < c)
    (hF : heckeGamma0 M p F = (c : ℂ) • G) (hG : heckeGamma0 M p G = F)
    {m : ℕ} (hFm : (qExpansion 1 (F : UpperHalfPlane → ℂ)).coeff m ≠ 0)
    (hGm : (qExpansion 1 (G : UpperHalfPlane → ℂ)).coeff m = 0) :
    2 * c * ((N / M).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).im = 0 := by
  obtain ⟨h₁, h₂⟩ := plane_eigen (p := p) hc.le hF hG
  have hne : ∀ s : ℂ, F + s • G ≠ 0 := by
    intro s h
    have hm := congrArg (coeffLin M m) h
    rw [map_add, map_smul, map_zero, coeffLin_apply, coeffLin_apply, hGm, smul_zero,
      add_zero] at hm
    exact hFm hm
  have hne' : F - ((Real.sqrt c : ℝ) : ℂ) • G ≠ 0 := by
    have e : F - ((Real.sqrt c : ℝ) : ℂ) • G = F + (-((Real.sqrt c : ℝ) : ℂ)) • G := by module
    rw [e]
    exact hne _
  have hsq : Real.sqrt c ≠ -Real.sqrt c := by
    have := Real.sqrt_pos.mpr hc
    linarith
  obtain ⟨hle, him⟩ := trace_sq_ge_of_two_eigen hMN hMN hp hpN (hne _) hne' h₁ h₂ hsq
  refine ⟨le_of_eq_of_le ?_ hle, him⟩
  rw [neg_sq, Real.sq_sqrt hc.le]
  ring

end Plane

/-! ### Reusable for every level `N` with `81 ∣ N`, `2 ∤ N` -/

/-- **Source-81 bound at `ℓ = 2`.** For `81 ∣ N`, `2 ∤ N`:
`6 · τ(N/81) ≤ Re tr(T₂² | S₂(Γ₀(N)))`, and the trace is real. -/
theorem gamma0_T2_sq_ge_of_81 (N : ℕ) [NeZero N] (h81 : 81 ∣ N) (h2 : ¬ 2 ∣ N) :
    6 * ((N / 81).divisors.card : ℝ) ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 2 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 2 ^ 2)).im = 0 := by
  have hp : Nat.Prime 2 := Nat.prime_two
  have hF : heckeGamma0 81 2 EA = ((3 : ℝ) : ℂ) • EC := by rw [T2_EA]; norm_num
  obtain ⟨h, him⟩ := trace_sq_ge_of_plane h81 hp ((Nat.Prime.coprime_iff_not_dvd hp).mpr h2)
    (c := 3) (by norm_num) hF T2_EC (m := 1) (by rw [coeff_one_EA]; norm_num) coeff_one_EC
  refine ⟨?_, him⟩
  linarith

/-- **Source-81 strict trace test at `ℓ = 2`.** For `81 ∣ N`, `2 ∤ N` and `τ(N/81) ≥ 2`
(i.e. `N ≠ 81`): `9 = (2+1)² < Re tr(T₂² | S₂(Γ₀(N)))`. -/
theorem gamma0_T2_sq_gt_of_81 (N : ℕ) [NeZero N] (h81 : 81 ∣ N) (h2 : ¬ 2 ∣ N)
    (hτ : 2 ≤ (N / 81).divisors.card) :
    9 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 2 ^ 2)).re := by
  have h := (gamma0_T2_sq_ge_of_81 N h81 h2).1
  have hτ' : (2 : ℝ) ≤ ((N / 81).divisors.card : ℝ) := by exact_mod_cast hτ
  linarith

/-! ### Level 567 -/

/-- `567 / 81 = 7` has the two divisors `1, 7`. -/
theorem card_divisors_567_81 : (567 / 81 : ℕ).divisors.card = 2 := by decide

theorem dvd_81_567 : 81 ∣ 567 := ⟨7, by norm_num⟩

theorem not_two_dvd_567 : ¬ 2 ∣ 567 := by decide

/-- Partial lemma: the `√3`-eigenspace of `T₂` on `S₂(Γ₀(567))` has dimension `≥ 2`
(`fPlus(τ)`, `fPlus(7τ)`). -/
theorem two_le_finrank_eigen567_pos :
    2 ≤ Module.finrank ℂ (eigenW 567 2 ((Real.sqrt 3 : ℝ) : ℂ)) := by
  have h := card_le_finrank_eigen (N := 567) dvd_81_567 (p := 2) Nat.prime_two (by norm_num)
    fPlus_ne_zero T2_fPlus
  rwa [card_divisors_567_81] at h

/-- Partial lemma: the `-√3`-eigenspace of `T₂` on `S₂(Γ₀(567))` has dimension `≥ 2`. -/
theorem two_le_finrank_eigen567_neg :
    2 ≤ Module.finrank ℂ (eigenW 567 2 ((-Real.sqrt 3 : ℝ) : ℂ)) := by
  have h := card_le_finrank_eigen (N := 567) dvd_81_567 (p := 2) Nat.prime_two (by norm_num)
    fMinus_ne_zero T2_fMinus
  rwa [card_divisors_567_81] at h

/-- Partial lemma: `12 ≤ Re tr(T₂² | S₂(Γ₀(567)))`, and the trace is real. -/
theorem result' :
    12 ≤ (LinearMap.trace ℂ (SH (Gamma0 567)) (heckeGamma0 567 2 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 567)) (heckeGamma0 567 2 ^ 2)).im = 0 := by
  obtain ⟨h, him⟩ := gamma0_T2_sq_ge_of_81 567 dvd_81_567 not_two_dvd_567
  rw [card_divisors_567_81] at h
  exact ⟨by norm_num at h; linarith, him⟩

/-- **Endpoint (stage Hecke567).** `(2 + 1)² = 9 < Re tr(T₂² | S₂(Γ₀(567)))` for the actual space
and the actual Hecke operator `HeckeInclusion.heckeGamma0 567 2`. The CM condition of
Proposition 4.1(a) is a separate input and is not asserted here. -/
theorem result :
    9 < (LinearMap.trace ℂ _
      ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 567 2) ^ 2)).re :=
  gamma0_T2_sq_gt_of_81 567 dvd_81_567 not_two_dvd_567 (by rw [card_divisors_567_81])

/-- **Corollary: every `X_Δ(567)`.** For every `Δ ≤ (ℤ/567)ˣ`, the paper's
`S₂ = tr(⟨2⟩⁻¹T₂² | S₂(Γ_Δ(567)))` satisfies `9 < Re S₂` and `Im S₂ = 0`. -/
theorem result_Delta (Δ : Subgroup (ZMod 567)ˣ) :
    9 < (LinearMap.trace ℂ (SDelta 567 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 567 Δ) (Paper60.gammaDelta_le_gamma0 567 Δ) 2
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 567 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 567 Δ) (Paper60.gammaDelta_le_gamma0 567 Δ) 2
        (by norm_num))).im = 0 := by
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := 567) dvd_rfl
    (Paper60.gamma1_le_gammaDelta 567 Δ) (Paper60.gammaDelta_le_gamma0 567 Δ) (p := 2)
    (by norm_num) (by norm_num)
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h := result
  rwa [pow_two] at h

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 9 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 567 2) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke567
