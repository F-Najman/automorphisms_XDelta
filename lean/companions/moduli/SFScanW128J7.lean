import SFScanW128Data

/-! Jet certificate 7 of `SFScanW128` (split for memory; s3). -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Paper60.SFScan.W128

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.CMBridgeWork.DimensionBridge Paper60.RMScan TauCeti

noncomputable section

theorem jcert7 : WJet1500.chkP (WJet1500.stepsFor ds (r 7)) (WJet1500.mono (ord 7)) (bs 7) = true ∧
    WJet1500.runP (WJet1500.stepsFor ds (r 7)) (WJet1500.mono (ord 7)) (bs 7) = jetLit 7 := by
  decide +kernel

end

end Paper60.SFScan.W128
