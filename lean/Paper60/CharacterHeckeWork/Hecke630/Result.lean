import Paper60.IndependentWork.Eta105Assembly.Result

/-! # Stage Hecke630 (parent C09): `144 < Re tr(T₁₁² | S₂(Γ₀(630)))`

Strict trace test of Proposition 4.1(a) at the residual level `N = 630`, `ℓ = 11`, on the
**actual** space `S₂(Γ₀(630))` with the actual operator `HeckeInclusion.heckeGamma0 630 11`.

No new trace computation: the bound is `Eta105Assembly.S11_gt` (source `148 ≤ Re tr(T₁₁²)` on the
actual `S₂(Γ₀(105))`) instantiated at the full group `Δ = ⊤`, together with
* `diamondH_gamma0`: diamond operators are trivial on `S₂(Γ₀(N))` (any `N`);
* `sumSqOp_gamma0`: hence `⟨p⟩⁻¹Tₚ² = Tₚ²` on `S₂(Γ₀(N))` (any `N`, any `p ∤ N`);
* `trace_sumSqOp_congr`: transport of the trace along an equality of groups `H = H'`;
* `trace_S11Op_top`: `tr(S11Op N ⊤) = tr((heckeGamma0 N 11)²)`, via `Eta105Assembly.gammaDelta_top`.

Reusable exports for later levels: `trace_sq_le_of_dvd` (Petersson monotonicity
`Re tr(Tₚ² | S₂(Γ₀(M))) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))` for `M ∣ N`, `p ∤ N` prime) and
`gamma0_T11_sq_gt` (`144 < Re tr(T₁₁² | S₂(Γ₀(N)))` whenever `105 ∣ N`, `11 ∤ N`, e.g. `840`).
The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke630

open CongruenceSubgroup Matrix.SpecialLinearGroup UpperHalfPlane
open TauCeti HeckeRing.GL2
open Paper60.IndependentWork Paper60.IndependentWork.HeckeInclusion
open scoped MatrixGroups ModularForm UpperHalfPlane

noncomputable section

/-- The diamond operators are trivial on `S₂(Γ₀(N))`. -/
theorem diamondH_gamma0 {N : ℕ} [NeZero N] (d : (ZMod N)ˣ) (f : SH (Gamma0 N)) :
    diamondH (Gamma1_le_Gamma0 N) le_rfl d f = f := by
  apply resH_injective (Gamma1_le_Gamma0 N)
  rw [resH_diamondH]
  obtain ⟨b, rfl⟩ := Gamma0Map_toHomUnits_surjective d
  exact (mem_range_resH_iff (Gamma1_le_Gamma0 N) le_rfl _).mp ⟨f, rfl⟩ b b.2

/-- On `S₂(Γ₀(N))` the paper's operator `⟨p⟩⁻¹Tₚ²` is `Tₚ²`. -/
theorem sumSqOp_gamma0 {N : ℕ} [NeZero N] {p : ℕ} [NeZero p] (hpN : p.Coprime N) :
    sumSqOp (Gamma1_le_Gamma0 N) le_rfl p hpN = heckeGamma0 N p ^ 2 := by
  apply LinearMap.ext
  intro f
  simp only [sumSqOp, sq, mul_apply_eq_comp, diamondH_gamma0]

/-- The trace of `sumSqOp` only depends on the group, not on the proofs or its presentation. -/
theorem trace_sumSqOp_congr {N : ℕ} [NeZero N] {H H' : Subgroup SL(2, ℤ)} (e : H = H')
    (h1 : Gamma1 N ≤ H) (h0 : H ≤ Gamma0 N) (h1' : Gamma1 N ≤ H') (h0' : H' ≤ Gamma0 N)
    {p : ℕ} [NeZero p] (hpN : p.Coprime N) :
    LinearMap.trace ℂ (SH H) (sumSqOp h1 h0 p hpN) =
      LinearMap.trace ℂ (SH H') (sumSqOp h1' h0' p hpN) := by
  subst e
  rfl

/-- **Identification of operators at `Δ = ⊤`.** The paper's `S₁₁` on `S₂(Γ_⊤(N))` is the trace of
the square of the actual `Γ₀(N)` operator `heckeGamma0 N 11`. -/
theorem trace_S11Op_top (N : ℕ) [NeZero N] (h11 : ¬ 11 ∣ N) :
    LinearMap.trace ℂ (SDelta N ⊤) (S11Op N ⊤ h11) =
      LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 11 ^ 2) := by
  rw [← sumSqOp_gamma0 (coprime_eleven h11)]
  exact trace_sumSqOp_congr (Eta105Assembly.gammaDelta_top N) _ _ _ _ _

/-- **Reusable monotonicity on `Γ₀`.** For `M ∣ N` and a prime `p ∤ N`,
`Re tr(Tₚ² | S₂(Γ₀(M))) ≤ Re tr(Tₚ² | S₂(Γ₀(N)))`, and the latter trace is real. -/
theorem trace_sq_le_of_dvd {M N : ℕ} [NeZero M] [NeZero N] (hMN : M ∣ N) {p : ℕ} [NeZero p]
    (hp : p.Prime) (hpN : p.Coprime N) :
    (LinearMap.trace ℂ (SH (Gamma0 M)) (heckeGamma0 M p ^ 2)).re ≤
        (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N p ^ 2)).im = 0 := by
  have h := trace_le_sumSq hMN (Gamma1_le_Gamma0 N) le_rfl hp hpN
  rw [sumSqOp_gamma0 hpN, ← sq] at h
  exact h

/-- **Reusable level-105 consequence.** For every `N` with `105 ∣ N` and `11 ∤ N`,
`(11+1)² = 144 < Re tr(T₁₁² | S₂(Γ₀(N)))`; this is `Eta105Assembly.S11_gt N ⊤`. -/
theorem gamma0_T11_sq_gt (N : ℕ) [NeZero N] (h105 : 105 ∣ N) (h11 : ¬ 11 ∣ N) :
    144 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 11 ^ 2)).re := by
  have h := (Eta105Assembly.S11_gt N ⊤ h105 h11).1
  rw [trace_S11Op_top N h11] at h
  have h144 : ((11 + 1 : ℝ) ^ 2) = 144 := by norm_num
  rw [h144] at h
  exact h

/-- The same bound, with the trace also real, by the direct `Γ₀` route (independent check of
the identification above, through `source_trace_ge_148` and `trace_sq_le_of_dvd`). -/
theorem gamma0_T11_sq_gt' (N : ℕ) [NeZero N] (h105 : 105 ∣ N) (h11 : ¬ 11 ∣ N) :
    144 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 11 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N 11 ^ 2)).im = 0 := by
  obtain ⟨hle, him⟩ := trace_sq_le_of_dvd h105 (p := 11) (by norm_num) (coprime_eleven h11)
  have hsrc := Eta105Assembly.source_trace_ge_148
  rw [show HeckeInclusion.T105 * HeckeInclusion.T105 = heckeGamma0 105 11 ^ 2 from
    (sq _).symm] at hsrc
  exact ⟨by linarith, him⟩

/-- **Endpoint (stage Hecke630).** -/
theorem result :
    144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 630 11) ^ 2)).re :=
  gamma0_T11_sq_gt 630 (by norm_num) Eta105Assembly.not_eleven_dvd_630

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 144 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 630 11) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke630
