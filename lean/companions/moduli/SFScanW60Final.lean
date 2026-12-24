import SFScanW60
import SFScanX0L60

/-! # SFScanW60Final · `¬ ScanOK` for the printed curve `(60, 0x822080000020882)` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Combines `SFScanW60.scan_fails_of_X0`
with s1's exact `S_ℓ(X₀(60))` (`SFScan.X0L60.trace{ℓ}`: 40, 48, 28, 156, 112, 72, 156, 160, 316 at
ℓ = 7, 11, 13, 17, 19, 23, 29, 31, 37). Bounded failure of the scan of `xdelta.m`; NOT `¬ Prop41`. -/

set_option autoImplicit false

namespace Paper60.SFScan.W60

open Paper60.OggPort.Scan Paper60.IndependentWork.GenusEnumeration

theorem X0_bound (ℓ : ℕ) [hp : Fact ℓ.Prime] (hg : ¬ ℓ ∣ 60) (hl : ℓ ≤ 37) :
    fullTrace (maskSub mF validF) ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2 := by
  have hpr := hp.out
  interval_cases ℓ
  all_goals first
    | (exfalso; revert hpr; decide)
    | (exfalso; exact hg (by decide))
    | skip
  · exact (X0L60.trace7 hg).trans_le (by norm_num)
  · exact (X0L60.trace11 hg).trans_le (by norm_num)
  · exact (X0L60.trace13 hg).trans_le (by norm_num)
  · exact (X0L60.trace17 hg).trans_le (by norm_num)
  · exact (X0L60.trace19 hg).trans_le (by norm_num)
  · exact (X0L60.trace23 hg).trans_le (by norm_num)
  · exact (X0L60.trace29 hg).trans_le (by norm_num)
  · exact (X0L60.trace31 hg).trans_le (by norm_num)
  · exact (X0L60.trace37 hg).trans_le (by norm_num)

/-- **The scan of `xdelta.m` does not report OK for `X_Δ(60)`, `Δ = ⟨−1, 43, 11⟩`
(mask `0x822080000020882`, genus 15, Table 1 row 29)**. Bounded failure; NOT `¬ Prop41`. -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 60 (maskSub m valid) :=
  scan_fails_of_X0 fun ℓ _ hg hl ↦ X0_bound ℓ hg hl

end Paper60.SFScan.W60

#print axioms Paper60.SFScan.W60.scan_fails
