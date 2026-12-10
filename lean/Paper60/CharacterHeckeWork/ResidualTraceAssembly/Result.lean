import Paper60.CharacterHeckeWork.Hecke510.Result
import Paper60.CharacterHeckeWork.Hecke630.Result
import Paper60.CharacterHeckeWork.Hecke840.Result
import Paper60.CharacterHeckeWork.Hecke720.Result
import Paper60.CharacterHeckeWork.Hecke1080.Result
import Paper60.CharacterHeckeWork.Hecke1440.Result
import Paper60.CharacterHeckeWork.Hecke6912.Result
import Paper60.CharacterHeckeWork.Hecke640.Result
import Paper60.CharacterHeckeWork.Hecke800.Result
import Paper60.CharacterHeckeWork.Hecke784.Result
import Paper60.CharacterHeckeWork.Hecke540.Result
import Paper60.CharacterHeckeWork.Hecke600.Result
import Paper60.CharacterHeckeWork.Hecke900.Result
import Paper60.CharacterHeckeWork.Hecke504.Result
import Paper60.CharacterHeckeWork.Hecke756.Result
import Paper60.CharacterHeckeWork.Hecke3072.Result
import Paper60.CharacterHeckeWork.Hecke972.Result
import Paper60.CharacterHeckeWork.Hecke567.Result
import Paper60.CharacterHeckeWork.Hecke570.Result
import Paper60.CharacterHeckeWork.ResidualLevelCoverage.Result

/-! # Stage ResidualTraceAssembly (parent C09): the 19 strict trace certificates of Remark 7.3

This module imports the 19 checked concrete stage endpoints `Paper60.CharacterHeckeWork.HeckeN.result`
and packages them. Nothing is re-proved or copied.

* `result` (the endpoint, at the exact stage type) is the conjunction of the 19 strict inequalities
  `(ℓ+1)² < Re tr(T_ℓ² | S₂(Γ₀(N)))`. They are stated on the actual spaces with the actual operators
  `HeckeInclusion.heckeGamma0 N ℓ`, in the `requires` order of `stages.json`.
* `StrictTraceX0 N ℓ` and `StrictTraceDelta N ℓ` are uniform predicates. The second one is the
  trace half of Proposition 4.1(a) on every intermediate curve `X_Δ(N)`, with
  `S_ℓ = tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(Γ_Δ(N)))` (`HeckeInclusion.sumSqOp`).
* `strictTraceDelta_of_X0` derives the `Γ_Δ` form from the `Γ₀` form for any prime `ℓ`, using
  `HeckeInclusion.trace_le_sumSq` with `M = N`.
* `stage_strictTrace` covers every `(N, ℓ)` in `ResidualLevelCoverage.stageLevelPrimes`.
  `residual_strictTrace` covers every level in `ResidualLevelCoverage.residualLevels`.
  `scan_split` gives the full scan dichotomy: either the gonality bound holds, or the level is
  residual and has a trace certificate.

**The (CM) half of Proposition 4.1(a) is NOT asserted or assumed anywhere in this module.**
See `HANDOFF.md`. -/

namespace Paper60.CharacterHeckeWork.ResidualTraceAssembly

open CongruenceSubgroup
open Paper60.IndependentWork.HeckeInclusion
open Paper60.CharacterHeckeWork.ResidualLevelCoverage

noncomputable section

/-- **Endpoint (stage ResidualTraceAssembly).** All 19 strict residual trace certificates, at the
exact type of `scripts/character-hecke-510/stages.json`. -/
theorem result :
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 510 7) ^ 2)).re) ∧
    (144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 630 11) ^ 2)).re) ∧
    (144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 840 11) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 720 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1080 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 1440 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 6912 7) ^ 2)).re) ∧
    (16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 640 3) ^ 2)).re) ∧
    (16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 800 3) ^ 2)).re) ∧
    (16 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 784 3) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 540 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 600 7) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 900 7) ^ 2)).re) ∧
    (196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 504 13) ^ 2)).re) ∧
    (196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 756 13) ^ 2)).re) ∧
    (36 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 3072 5) ^ 2)).re) ∧
    (196 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 972 13) ^ 2)).re) ∧
    (9 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 567 2) ^ 2)).re) ∧
    (64 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 570 7) ^ 2)).re) :=
  ⟨Hecke510.result, Hecke630.result, Hecke840.result, Hecke720.result, Hecke1080.result,
    Hecke1440.result, Hecke6912.result, Hecke640.result, Hecke800.result, Hecke784.result,
    Hecke540.result, Hecke600.result, Hecke900.result, Hecke504.result, Hecke756.result,
    Hecke3072.result, Hecke972.result, Hecke567.result, Hecke570.result⟩

/-! ## Uniform packaging (partial lemmas, separate names) -/

/-- Strict trace test of Proposition 4.1(a) on `X₀(N)`: `(ℓ+1)² < Re tr(T_ℓ² | S₂(Γ₀(N)))`.
The `NeZero` instances are Props, so the choice of instance does not matter. -/
def StrictTraceX0 (N ℓ : ℕ) : Prop :=
  ∀ [NeZero N] [NeZero ℓ],
    ((ℓ : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N ℓ ^ 2)).re

/-- Strict trace test of Proposition 4.1(a) on every `X_Δ(N)`. For every `Δ ≤ (ℤ/N)ˣ` it asks for
`(ℓ+1)² < Re S_ℓ` and `Im S_ℓ = 0`, where `S_ℓ = tr(⟨ℓ⟩⁻¹T_ℓ² | S₂(Γ_Δ(N)))`. -/
def StrictTraceDelta (N ℓ : ℕ) : Prop :=
  ∀ [NeZero N] [NeZero ℓ] (hℓ : ℓ.Coprime N) (Δ : Subgroup (ZMod N)ˣ),
    ((ℓ : ℝ) + 1) ^ 2 < (LinearMap.trace ℂ (SDelta N Δ)
        (sumSqOp (Paper60.gamma1_le_gammaDelta N Δ) (Paper60.gammaDelta_le_gamma0 N Δ) ℓ hℓ)).re ∧
      (LinearMap.trace ℂ (SDelta N Δ)
        (sumSqOp (Paper60.gamma1_le_gammaDelta N Δ) (Paper60.gammaDelta_le_gamma0 N Δ) ℓ hℓ)).im = 0

/-- Constructor: from a concrete stage bound `c < Re tr(T_ℓ²)` with `c = (ℓ+1)²`. -/
theorem strictTraceX0_of {N ℓ : ℕ} [NeZero N] [NeZero ℓ] {c : ℝ} (hc : ((ℓ : ℝ) + 1) ^ 2 = c)
    (h : c < (LinearMap.trace ℂ (SH (Gamma0 N)) (heckeGamma0 N ℓ ^ 2)).re) :
    StrictTraceX0 N ℓ := by
  intro _ _
  rw [hc]
  exact h

/-- **Γ₀ ⇒ Γ_Δ.** For prime `ℓ`, the strict `Γ₀(N)` certificate gives the strict certificate on
every `X_Δ(N)`. The proof is `HeckeInclusion.trace_le_sumSq` with `M = N`. -/
theorem strictTraceDelta_of_X0 {N ℓ : ℕ} (hℓ : ℓ.Prime) (h : StrictTraceX0 N ℓ) :
    StrictTraceDelta N ℓ := by
  intro _ _ hcop Δ
  obtain ⟨hle, him⟩ := trace_le_sumSq (M := N) dvd_rfl (Paper60.gamma1_le_gammaDelta N Δ)
    (Paper60.gammaDelta_le_gamma0 N Δ) hℓ hcop
  refine ⟨lt_of_lt_of_le ?_ hle, him⟩
  have h' := h
  rwa [pow_two (heckeGamma0 N ℓ)] at h'

/-! ### The 19 concrete certificates in uniform form -/

theorem x0_510 : StrictTraceX0 510 7 := strictTraceX0_of (by norm_num) Hecke510.result
theorem x0_630 : StrictTraceX0 630 11 := strictTraceX0_of (by norm_num) Hecke630.result
theorem x0_840 : StrictTraceX0 840 11 := strictTraceX0_of (by norm_num) Hecke840.result
theorem x0_720 : StrictTraceX0 720 7 := strictTraceX0_of (by norm_num) Hecke720.result
theorem x0_1080 : StrictTraceX0 1080 7 := strictTraceX0_of (by norm_num) Hecke1080.result
theorem x0_1440 : StrictTraceX0 1440 7 := strictTraceX0_of (by norm_num) Hecke1440.result
theorem x0_6912 : StrictTraceX0 6912 7 := strictTraceX0_of (by norm_num) Hecke6912.result
theorem x0_640 : StrictTraceX0 640 3 := strictTraceX0_of (by norm_num) Hecke640.result
theorem x0_800 : StrictTraceX0 800 3 := strictTraceX0_of (by norm_num) Hecke800.result
theorem x0_784 : StrictTraceX0 784 3 := strictTraceX0_of (by norm_num) Hecke784.result
theorem x0_540 : StrictTraceX0 540 7 := strictTraceX0_of (by norm_num) Hecke540.result
theorem x0_600 : StrictTraceX0 600 7 := strictTraceX0_of (by norm_num) Hecke600.result
theorem x0_900 : StrictTraceX0 900 7 := strictTraceX0_of (by norm_num) Hecke900.result
theorem x0_504 : StrictTraceX0 504 13 := strictTraceX0_of (by norm_num) Hecke504.result
theorem x0_756 : StrictTraceX0 756 13 := strictTraceX0_of (by norm_num) Hecke756.result
theorem x0_3072 : StrictTraceX0 3072 5 := strictTraceX0_of (by norm_num) Hecke3072.result
theorem x0_972 : StrictTraceX0 972 13 := strictTraceX0_of (by norm_num) Hecke972.result
theorem x0_567 : StrictTraceX0 567 2 := strictTraceX0_of (by norm_num) Hecke567.result
theorem x0_570 : StrictTraceX0 570 7 := strictTraceX0_of (by norm_num) Hecke570.result

/-- Every stage pair `(N, ℓ)` of `ResidualLevelCoverage.stageLevelPrimes` carries the strict
`Γ₀(N)` certificate. -/
theorem stage_strictTraceX0 : ∀ p ∈ stageLevelPrimes, StrictTraceX0 p.1 p.2 := by
  simp only [stageLevelPrimes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true]
  exact ⟨x0_510, x0_630, x0_840, x0_720, x0_1080, x0_1440, x0_6912, x0_640, x0_800, x0_784,
    x0_540, x0_600, x0_900, x0_504, x0_756, x0_3072, x0_972, x0_567, x0_570⟩

/-- Every stage prime is prime and does not divide its level (from `stagePrimes_valid`). -/
theorem stage_prime {p : ℕ × ℕ} (hp : p ∈ stageLevelPrimes) : p.2.Prime ∧ ¬p.2 ∣ p.1 :=
  of_decide_eq_true (List.all_eq_true.mp stagePrimes_valid p hp)

/-- Every stage pair carries both certificates: on `X₀(N)` and on every `X_Δ(N)`. -/
theorem stage_strictTrace {p : ℕ × ℕ} (hp : p ∈ stageLevelPrimes) :
    p.2.Prime ∧ ¬p.2 ∣ p.1 ∧ StrictTraceX0 p.1 p.2 ∧ StrictTraceDelta p.1 p.2 := by
  obtain ⟨hpr, hnd⟩ := stage_prime hp
  have hx : StrictTraceX0 p.1 p.2 := @stage_strictTraceX0 p hp
  exact ⟨hpr, hnd, hx, strictTraceDelta_of_X0 hpr hx⟩

/-- **Residual coverage with certificates.** Each of the 19 residual levels `n` of Remark 7.3 has
a prime `ℓ ∤ n` with the strict trace certificate, both on `X₀(n)` and on every `X_Δ(n)`. -/
theorem residual_strictTrace {n : ℕ} (hn : n ∈ residualLevels) :
    ∃ ℓ, ℓ.Prime ∧ ¬ℓ ∣ n ∧ StrictTraceX0 n ℓ ∧ StrictTraceDelta n ℓ := by
  obtain ⟨ℓ, hmem, -, -⟩ := residual_has_stage hn
  exact ⟨ℓ, stage_strictTrace hmem⟩

/-- **Scan dichotomy (trace half only).** Every level of `Levels.scanX0Levels` falls into one of
two cases:
* it satisfies the arithmetic `combinedGonalityBound` and is not an exact level; or
* it is residual and carries the strict trace certificate.

No gonality or CM conclusion is drawn here. -/
theorem scan_split {n : ℕ} (hn : n ∈ Paper60.Levels.scanX0Levels) :
    (Paper60.Levels.combinedGonalityBound n ∧ n ∉ Paper60.Levels.exactLevels) ∨
      (n ∈ residualLevels ∧
        ∃ ℓ, ℓ.Prime ∧ ¬ℓ ∣ n ∧ StrictTraceX0 n ℓ ∧ StrictTraceDelta n ℓ) := by
  by_cases hr : n ∈ residualLevels
  · exact Or.inr ⟨hr, residual_strictTrace hr⟩
  · exact Or.inl (combinedGonalityBound_of_not_residual hn hr)

/-! ### Γ_Δ certificates at 630 and 840 (their stages do not export them) -/

/-- `Γ_Δ(630)` certificate with `ℓ = 11`, via the uniform route `strictTraceDelta_of_X0`. -/
theorem result_Delta_630 (Δ : Subgroup (ZMod 630)ˣ) :
    144 < (LinearMap.trace ℂ (SDelta 630 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 630 Δ) (Paper60.gammaDelta_le_gamma0 630 Δ) 11
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 630 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 630 Δ) (Paper60.gammaDelta_le_gamma0 630 Δ) 11
        (by norm_num))).im = 0 := by
  have h := strictTraceDelta_of_X0 (by norm_num) x0_630 (by norm_num) Δ
  norm_num at h ⊢
  exact h

/-- `Γ_Δ(840)` certificate with `ℓ = 11`, via the uniform route `strictTraceDelta_of_X0`. -/
theorem result_Delta_840 (Δ : Subgroup (ZMod 840)ˣ) :
    144 < (LinearMap.trace ℂ (SDelta 840 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 840 Δ) (Paper60.gammaDelta_le_gamma0 840 Δ) 11
        (by norm_num))).re ∧
    (LinearMap.trace ℂ (SDelta 840 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 840 Δ) (Paper60.gammaDelta_le_gamma0 840 Δ) 11
        (by norm_num))).im = 0 := by
  have h := strictTraceDelta_of_X0 (by norm_num) x0_840 (by norm_num) Δ
  norm_num at h ⊢
  exact h

/-- Cross-check at 630 through the independent level-105 route `Eta105Assembly.S11_gt`.
(`S11Op` is `sumSqOp … 11` by definition.) -/
theorem result_Delta_630' (Δ : Subgroup (ZMod 630)ˣ) :
    144 < (LinearMap.trace ℂ (SDelta 630 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 630 Δ) (Paper60.gammaDelta_le_gamma0 630 Δ) 11
        (by norm_num))).re := by
  have h := (Paper60.IndependentWork.Eta105Assembly.S11_gt 630 Δ (by norm_num)
    Paper60.IndependentWork.Eta105Assembly.not_eleven_dvd_630).1
  norm_num at h
  exact h

/-- Cross-check at 840 through `Eta105Assembly.S11_gt`. -/
theorem result_Delta_840' (Δ : Subgroup (ZMod 840)ˣ) :
    144 < (LinearMap.trace ℂ (SDelta 840 Δ)
      (sumSqOp (Paper60.gamma1_le_gammaDelta 840 Δ) (Paper60.gammaDelta_le_gamma0 840 Δ) 11
        (by norm_num))).re := by
  have h := (Paper60.IndependentWork.Eta105Assembly.S11_gt 840 Δ Hecke840.dvd_105_840
    Hecke840.not_eleven_dvd_840).1
  norm_num at h
  exact h

end

end Paper60.CharacterHeckeWork.ResidualTraceAssembly
