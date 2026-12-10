import Paper60.IndependentWork.Trace105.Result
import Paper60.IndependentWork.Eta105Closure.Result
import Paper60.IndependentWork.HeckeInclusion.Result

/-!
# Level-105 Hecke witness for the five residual curves (G01 assembly)

* `trace105_T_eq`: the two constructions of the actual `T₁₁` on `S₂(Γ₀(105))`
  (`Trace105.T` and `HeckeInclusion.T105`) coincide.
* `source_trace_ge_148`: `148 ≤ Re tr(T₁₁² | S₂(Γ₀(105)))`, unconditionally, from the explicit
  13-dimensional `T₁₁`-stable eta-quotient subspace `Eta105Closure.W` (trace exactly 148 there)
  and Petersson monotonicity `Trace105.re_trace_T_sq_restrict_le`.
* `S11_ge_148`: for every `N` with `105 ∣ N`, `11 ∤ N` and every `Δ ≤ (ℤ/N)ˣ`,
  `148 ≤ Re S₁₁` and `Im S₁₁ = 0`, where `S₁₁ = tr(⟨11⟩⁻¹T₁₁² | S₂(Γ_Δ(N)))`.
* `result`: the five residual curves — every `Γ_Δ(630)` (in particular the three index-two
  covers) and `X₀(1050)`, `X₀(1260)` (`Δ = ⊤`, see `gammaDelta_top`) — satisfy
  `(11+1)² < Re S₁₁` and `Im S₁₁ = 0`.
-/

namespace Paper60.IndependentWork.Eta105Assembly

open CongruenceSubgroup
open Paper60.IndependentWork

/-- `Trace105.T` and `HeckeInclusion.T105` are the same operator on `S₂(Γ₀(105))`. -/
theorem trace105_T_eq : Trace105.T = HeckeInclusion.T105 := by
  apply LinearMap.ext
  intro f
  apply Trace105.restrictGammaOne_injective
  rw [Trace105.restrict_T]
  exact (HeckeInclusion.resH_heckeH (CongruenceSubgroup.Gamma1_le_Gamma0 105) le_rfl 11 f).symm

/-- Unconditional source bound: `148 ≤ Re tr(T₁₁² | S₂(Γ₀(105)))` on the actual space. -/
theorem source_trace_ge_148 :
    (148 : ℝ) ≤ (LinearMap.trace ℂ HeckeInclusion.S105
      (HeckeInclusion.T105 * HeckeInclusion.T105)).re := by
  have h := Trace105.re_trace_T_sq_restrict_le Eta105Closure.W Eta105Closure.W_stable
  rw [Eta105Closure.trace_W, trace105_T_eq] at h
  norm_num at h
  exact h

/-- The strict form `(11+1)² < Re tr(T₁₁²)` at the operator `HeckeInclusion.T105`. -/
theorem source_trace_gt_144 :
    ((11 + 1 : ℝ) ^ 2) < (LinearMap.trace ℂ HeckeInclusion.S105
      (HeckeInclusion.T105 * HeckeInclusion.T105)).re := by
  have := source_trace_ge_148
  norm_num at this ⊢
  linarith

/-- Transfer to every intermediate level: `148 ≤ Re S₁₁` and `S₁₁` is real. -/
theorem S11_ge_148 (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (h105 : 105 ∣ N)
    (h11 : ¬ 11 ∣ N) :
    (148 : ℝ) ≤ (LinearMap.trace ℂ (HeckeInclusion.SDelta N Δ)
        (HeckeInclusion.S11Op N Δ h11)).re ∧
      (LinearMap.trace ℂ (HeckeInclusion.SDelta N Δ) (HeckeInclusion.S11Op N Δ h11)).im = 0 := by
  obtain ⟨-, -, hle, him⟩ := HeckeInclusion.result N Δ h105 h11
  exact ⟨source_trace_ge_148.trans hle, him⟩

/-- Unconditional replacement for `HeckeInclusion.S11_gt_of_trace`. -/
theorem S11_gt (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) (h105 : 105 ∣ N)
    (h11 : ¬ 11 ∣ N) :
    ((11 + 1 : ℝ) ^ 2 < (LinearMap.trace ℂ (HeckeInclusion.SDelta N Δ)
        (HeckeInclusion.S11Op N Δ h11)).re) ∧
      (LinearMap.trace ℂ (HeckeInclusion.SDelta N Δ) (HeckeInclusion.S11Op N Δ h11)).im = 0 := by
  obtain ⟨h, him⟩ := S11_ge_148 N Δ h105 h11
  exact ⟨by norm_num at h ⊢; linarith, him⟩

/-- For `Δ = ⊤` the intermediate group is `Γ₀(N)`, so `SDelta N ⊤` is `S₂(Γ₀(N))`. -/
theorem gammaDelta_top (N : ℕ) : Paper60.gammaDelta N ⊤ = Gamma0 N := by
  rw [Paper60.gammaDelta, Subgroup.comap_top, ← MonoidHom.range_eq_map, Subgroup.range_subtype]

theorem not_eleven_dvd_630 : ¬ 11 ∣ 630 := by decide
theorem not_eleven_dvd_1050 : ¬ 11 ∣ 1050 := by decide
theorem not_eleven_dvd_1260 : ¬ 11 ∣ 1260 := by decide

/-- **Endpoint (G01 Hecke witness).** The source bound on the actual `S₂(Γ₀(105))`, and
`(11+1)² < Re S₁₁`, `Im S₁₁ = 0` for the five residual curves: every `X_Δ(630)` (this includes
the three index-two covers with `-1 ∈ Δ`), `X₀(1050)` and `X₀(1260)` (taken as `Δ = ⊤`;
`gammaDelta_top` identifies the group with `Γ₀(N)`). -/
theorem result :
    144 < (LinearMap.trace ℂ Trace105.S (Trace105.T * Trace105.T)).re ∧
    (∀ Δ : Subgroup (ZMod 630)ˣ,
      (11 + 1 : ℝ) ^ 2 < (LinearMap.trace ℂ (HeckeInclusion.SDelta 630 Δ)
          (HeckeInclusion.S11Op 630 Δ not_eleven_dvd_630)).re ∧
        (LinearMap.trace ℂ (HeckeInclusion.SDelta 630 Δ)
          (HeckeInclusion.S11Op 630 Δ not_eleven_dvd_630)).im = 0) ∧
    ((11 + 1 : ℝ) ^ 2 < (LinearMap.trace ℂ (HeckeInclusion.SDelta 1050 ⊤)
          (HeckeInclusion.S11Op 1050 ⊤ not_eleven_dvd_1050)).re ∧
        (LinearMap.trace ℂ (HeckeInclusion.SDelta 1050 ⊤)
          (HeckeInclusion.S11Op 1050 ⊤ not_eleven_dvd_1050)).im = 0) ∧
    ((11 + 1 : ℝ) ^ 2 < (LinearMap.trace ℂ (HeckeInclusion.SDelta 1260 ⊤)
          (HeckeInclusion.S11Op 1260 ⊤ not_eleven_dvd_1260)).re ∧
        (LinearMap.trace ℂ (HeckeInclusion.SDelta 1260 ⊤)
          (HeckeInclusion.S11Op 1260 ⊤ not_eleven_dvd_1260)).im = 0) := by
  refine ⟨Eta105Closure.result, fun Δ ↦ S11_gt 630 Δ (by norm_num) not_eleven_dvd_630,
    S11_gt 1050 ⊤ (by norm_num) not_eleven_dvd_1050,
    S11_gt 1260 ⊤ (by norm_num) not_eleven_dvd_1260⟩

end Paper60.IndependentWork.Eta105Assembly
