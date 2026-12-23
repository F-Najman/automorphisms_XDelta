import SFScanW128
import SFScanR128

/-! # SFScanW128Final · `¬ ScanOK` for the printed curve `(128, 0x82828282828282828282828282828282)` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Combines `SFScanW128.scan_fails_of_X0`
with s2's exact `S_ℓ(X₀(128))` (`SFScan.R128.trace{ℓ}`: 16, 36, 64, 16, 196, 36, 16, 64, 644, 0, 420 at
ℓ = 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37). Bounded failure of the scan of `xdelta.m`; NOT `¬ Prop41`. -/

set_option autoImplicit false

namespace Paper60.SFScan.W128

open Paper60.OggPort.Scan Paper60.IndependentWork.GenusEnumeration

theorem X0_bound (ℓ : ℕ) [hp : Fact ℓ.Prime] (hg : ¬ ℓ ∣ 128) (hl : ℓ ≤ 37) :
    fullTrace (maskSub mF validF) ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2 := by
  have hpr := hp.out
  interval_cases ℓ
  all_goals first
    | (exfalso; revert hpr; decide)
    | (exfalso; exact hg (by decide))
    | skip
  · exact (R128.trace3 hg).trans_le (by norm_num)
  · exact (R128.trace5 hg).trans_le (by norm_num)
  · exact (R128.trace7 hg).trans_le (by norm_num)
  · exact (R128.trace11 hg).trans_le (by norm_num)
  · exact (R128.trace13 hg).trans_le (by norm_num)
  · exact (R128.trace17 hg).trans_le (by norm_num)
  · exact (R128.trace19 hg).trans_le (by norm_num)
  · exact (R128.trace23 hg).trans_le (by norm_num)
  · exact (R128.trace29 hg).trans_le (by norm_num)
  · exact (R128.trace31 hg).trans_le (by norm_num)
  · exact (R128.trace37 hg).trans_le (by norm_num)

/-- **The scan of `xdelta.m` does not report OK for `X_Δ(128)`, `Δ = ⟨−1, 25, 127⟩`
(mask `0x82828282828282828282828282828282`, genus 17, Table 1 row 39)**. Bounded failure; NOT `¬ Prop41`. -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 128 (maskSub m valid) :=
  scan_fails_of_X0 fun ℓ _ hg hl ↦ X0_bound ℓ hg hl

end Paper60.SFScan.W128

#print axioms Paper60.SFScan.W128.scan_fails
