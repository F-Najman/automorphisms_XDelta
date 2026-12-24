import SFScanRP37
import SFScanR373
import SFScanRP43
import SFScanRE57
import SFScanRP61
import SFScanR128

/-! # SFScanRAll: the six non-Eisenstein S-only curves of the 87 (s2, target 1; import sink)

Manuscript `main.tex` at `fd7834f`, l. 574–585 (the 87 curves left by the scan of §§7–8, `xdelta.m`).
For `X₀(37)`, `X_Δ(37)` (index 3), `X₀(43)`, `X₀(57)`, `X₀(61)` and `X₀(128)` the BOUNDED scan reports
no witness: `¬ ScanOK` (`SFScanDef`; a) and b) fail at every good prime `ℓ ≤ 37` because the exact
`S_ℓ` is `≤ (ℓ+1)²`, c) fails on all 87). This is NOT `¬ Prop41` (no statement about `ℓ > 37`).
Bases: quaternary theta series (prime levels 37, 43, 61; Eichler order at 57), lemma82 eta quotients
(128), and theta series plus cubic-character Eisenstein products (37/3). -/

namespace Paper60.SFScan.RAll

theorem six_scan_fails :
    ¬ ScanOK 37 RP37.Δ ∧ ¬ ScanOK 37 R373.Δ ∧ ¬ ScanOK 43 RP43.Δ ∧ ¬ ScanOK 57 RE57.Δ ∧
      ¬ ScanOK 61 RP61.Δ ∧ ¬ ScanOK 128 R128.Δ :=
  ⟨RP37.scan_fails, R373.scan_fails, RP43.scan_fails, RE57.scan_fails, RP61.scan_fails,
    R128.scan_fails⟩

#print axioms six_scan_fails

end Paper60.SFScan.RAll
