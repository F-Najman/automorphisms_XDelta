import Paper60.CharacterHeckeWork.Hecke630.Result

/-! # Stage Hecke840 (parent C09): `144 < Re tr(T₁₁² | S₂(Γ₀(840)))`

Strict trace test of Proposition 4.1(a) at the residual level `N = 840`, `ℓ = 11`, on the
**actual** space `S₂(Γ₀(840))` with the actual operator `HeckeInclusion.heckeGamma0 840 11`.

No new trace computation. The bound is `Eta105Assembly.S11_gt 840 ⊤` (source
`148 ≤ Re tr(T₁₁² | S₂(Γ₀(105)))`), identified with the `Γ₀(840)` operator by the
all-`N` comparison `Hecke630.trace_S11Op_top` (`gammaDelta N ⊤ = Gamma0 N`, trivial diamonds).
The CM condition of Proposition 4.1(a) is **not** part of this statement. -/

namespace Paper60.CharacterHeckeWork.Hecke840

open CongruenceSubgroup
open Paper60.IndependentWork Paper60.IndependentWork.HeckeInclusion

noncomputable section

theorem not_eleven_dvd_840 : ¬ 11 ∣ 840 := by decide

theorem dvd_105_840 : 105 ∣ 840 := ⟨8, by norm_num⟩

/-- `S11_gt 840 ⊤` itself, before the identification (partial lemma, for the record). -/
theorem S11_gt_840_top :
    ((11 + 1 : ℝ) ^ 2 < (LinearMap.trace ℂ (SDelta 840 ⊤) (S11Op 840 ⊤ not_eleven_dvd_840)).re) ∧
      (LinearMap.trace ℂ (SDelta 840 ⊤) (S11Op 840 ⊤ not_eleven_dvd_840)).im = 0 :=
  Eta105Assembly.S11_gt 840 ⊤ dvd_105_840 not_eleven_dvd_840

/-- **Endpoint (stage Hecke840).** `S11_gt 840 ⊤` transported along `trace_S11Op_top`;
this is `Hecke630.gamma0_T11_sq_gt 840`. -/
theorem result :
    144 < (LinearMap.trace ℂ _ ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 840 11) ^ 2)).re :=
  Hecke630.gamma0_T11_sq_gt 840 dvd_105_840 not_eleven_dvd_840

/-- Independent route: `source_trace_ge_148` + Γ₀ monotonicity; also shows the trace is real. -/
theorem result' :
    144 < (LinearMap.trace ℂ (SH (Gamma0 840)) (heckeGamma0 840 11 ^ 2)).re ∧
      (LinearMap.trace ℂ (SH (Gamma0 840)) (heckeGamma0 840 11 ^ 2)).im = 0 :=
  Hecke630.gamma0_T11_sq_gt' 840 dvd_105_840 not_eleven_dvd_840

/-- Stage-type replay (same statement as `scripts/character-hecke-510/stages.json`). -/
example : 144 < (LinearMap.trace ℂ _
    ((Paper60.IndependentWork.HeckeInclusion.heckeGamma0 840 11) ^ 2)).re := result

end

end Paper60.CharacterHeckeWork.Hecke840
