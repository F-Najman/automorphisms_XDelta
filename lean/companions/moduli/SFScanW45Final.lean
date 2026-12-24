import SFScanW45
import SFScanX0L45

/-! # SFScanW45Final · `¬ ScanOK` for the printed curve `(45, 0x1204a4094812)` (s3)

Worker s3 (Claude Opus 5.5), scan follow-up, 23 Dec 2026. Combines `SFScanW45.scan_fails_of_X0`
(`¬ C1` and `S_ℓ − 2 SW_ℓ ≤ S_ℓ(X₀(45))`) with s1's exact `S_ℓ(X₀(45))`
(`SFScan.X0L45.trace{ℓ}`: 3, 0, 48, 12, 12, 48, 0, 12, 0, 300 at ℓ = 2, 7, …, 37).
Bounded failure of the scan of `xdelta.m`; NOT `¬ Prop41`. -/

set_option autoImplicit false

namespace Paper60.SFScan.W45

open Paper60.OggPort.Scan

theorem X0_bound (ℓ : ℕ) [hp : Fact ℓ.Prime] (hg : ¬ ℓ ∣ 45) (hl : ℓ ≤ 37) :
    fullTrace ΔF ℓ hg ≤ ((ℓ : ℝ) + 1) ^ 2 := by
  have hpr := hp.out
  interval_cases ℓ
  all_goals first
    | (exfalso; revert hpr; decide)
    | (exfalso; exact hg (by decide))
    | skip
  · exact (X0L45.trace2 hg).trans_le (by norm_num)
  · exact (X0L45.trace7 hg).trans_le (by norm_num)
  · exact (X0L45.trace11 hg).trans_le (by norm_num)
  · exact (X0L45.trace13 hg).trans_le (by norm_num)
  · exact (X0L45.trace17 hg).trans_le (by norm_num)
  · exact (X0L45.trace19 hg).trans_le (by norm_num)
  · exact (X0L45.trace23 hg).trans_le (by norm_num)
  · exact (X0L45.trace29 hg).trans_le (by norm_num)
  · exact (X0L45.trace31 hg).trans_le (by norm_num)
  · exact (X0L45.trace37 hg).trans_le (by norm_num)

/-- **The scan of `xdelta.m` does not report OK for `X_Δ(45)`, `Δ = ⟨−1, 34, 44⟩`
(mask `0x1204a4094812`, genus 5)**: `C1` fails and `S_ℓ − 2 SW_ℓ ≤ (ℓ+1)²` at every good
`ℓ ≤ 37`; branch c) fails for every printed curve. Bounded failure; NOT `¬ Prop41`. -/
theorem scan_fails : ¬ Paper60.SFScan.ScanOK 45 Δ :=
  scan_fails_of_X0 fun ℓ _ hg hl ↦ X0_bound ℓ hg hl

end Paper60.SFScan.W45

#print axioms Paper60.SFScan.W45.scan_fails
