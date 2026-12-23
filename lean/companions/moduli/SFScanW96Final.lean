import SFScanW96
import SFScanX0L96

/-! # SFScanW96Final · `¬ ScanOK` for the printed curve `(96, 0x880022880022880022880022)` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Combines `SFScanW96.scan_fails_of_X0`
with s1's exact `S_ℓ(X₀(96))` (`SFScan.X0L96.trace{ℓ}`: 36, 32, 112, 100, 100, 112, 320, 388, 352, 196 at
ℓ = 5, 7, 11, 13, 17, 19, 23, 29, 31, 37). Bounded failure of the scan of `xdelta.m`; NOT `¬ Prop41`. -/

set_option autoImplicit false

namespace Paper60.SFScan.W96

open Paper60.OggPort.Scan Paper60.IndependentWork.GenusEnumeration

theorem X0_bound (ℓ : ℕ) [hp : Fact ℓ.Prime] (hg : ¬ ℓ ∣ 96) (hl : ℓ ≤ 37) :
    fullTrace (maskSub mF validF) ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2 := by
  have hpr := hp.out
  interval_cases ℓ
  all_goals first
    | (exfalso; revert hpr; decide)
    | (exfalso; exact hg (by decide))
    | skip
  · exact (X0L96.trace5 hg).trans_le (by norm_num)
  · exact (X0L96.trace7 hg).trans_le (by norm_num)
  · exact (X0L96.trace11 hg).trans_le (by norm_num)
  · exact (X0L96.trace13 hg).trans_le (by norm_num)
  · exact (X0L96.trace17 hg).trans_le (by norm_num)
  · exact (X0L96.trace19 hg).trans_le (by norm_num)
  · exact (X0L96.trace23 hg).trans_le (by norm_num)
  · exact (X0L96.trace29 hg).trans_le (by norm_num)
  · exact (X0L96.trace31 hg).trans_le (by norm_num)
  · exact (X0L96.trace37 hg).trans_le (by norm_num)

/-- **The scan of `xdelta.m` does not report OK for `X_Δ(96)`, `Δ = ⟨−1, 43, 95⟩`
(mask `0x880022880022880022880022`, genus 17, Table 1 row 37)**. Bounded failure; NOT `¬ Prop41`. -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 96 (maskSub m valid) :=
  scan_fails_of_X0 fun ℓ _ hg hl ↦ X0_bound ℓ hg hl

end Paper60.SFScan.W96

#print axioms Paper60.SFScan.W96.scan_fails
