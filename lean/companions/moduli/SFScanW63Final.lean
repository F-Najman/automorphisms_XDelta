import SFScanW63
import SFScanX0L63

/-! # SFScanW63Final · `¬ ScanOK` for the printed curve `(63, 0x4c00ca6006530032)` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Combines `SFScanW63.scan_fails_of_X0`
with s1's exact `S_ℓ(X₀(63))` (`SFScan.X0L63.trace{ℓ}`: 9, 36, 72, 20, 132, 80, 24, 12, 32, 116 at
ℓ = 2, 5, 11, …, 37). Bounded failure of the scan of `xdelta.m`; NOT `¬ Prop41`. -/

set_option autoImplicit false

namespace Paper60.SFScan.W63

open Paper60.OggPort.Scan Paper60.IndependentWork.GenusEnumeration

theorem X0_bound (ℓ : ℕ) [hp : Fact ℓ.Prime] (hg : ¬ ℓ ∣ 63) (hl : ℓ ≤ 37) :
    fullTrace (maskSub mF validF) ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2 := by
  have hpr := hp.out
  interval_cases ℓ
  all_goals first
    | (exfalso; revert hpr; decide)
    | (exfalso; exact hg (by decide))
    | skip
  · exact (X0L63.trace2 hg).trans_le (by norm_num)
  · exact (X0L63.trace5 hg).trans_le (by norm_num)
  · exact (X0L63.trace11 hg).trans_le (by norm_num)
  · exact (X0L63.trace13 hg).trans_le (by norm_num)
  · exact (X0L63.trace17 hg).trans_le (by norm_num)
  · exact (X0L63.trace19 hg).trans_le (by norm_num)
  · exact (X0L63.trace23 hg).trans_le (by norm_num)
  · exact (X0L63.trace29 hg).trans_le (by norm_num)
  · exact (X0L63.trace31 hg).trans_le (by norm_num)
  · exact (X0L63.trace37 hg).trans_le (by norm_num)

/-- **The scan of `xdelta.m` does not report OK for `X_Δ(63)`, `Δ = ⟨−1, 59, 37⟩`
(mask `0x4c00ca6006530032`, genus 9, Table 1 row 30)**. Bounded failure; NOT `¬ Prop41`. -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 63 (maskSub m valid) :=
  scan_fails_of_X0 fun ℓ _ hg hl ↦ X0_bound ℓ hg hl

end Paper60.SFScan.W63

#print axioms Paper60.SFScan.W63.scan_fails
