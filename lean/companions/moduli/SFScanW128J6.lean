import SFScanW128Data

/-! Jet certificate 6 of `SFScanW128` (split for memory; s3). -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 0

namespace Paper60.SFScan.W128

open Paper60.OggPort.Scan Paper60.OggPort.Scan.Eta Paper60.IndependentWork.GenusEnumeration
open Paper60.CMBridgeWork.DimensionBridge Paper60.RMScan TauCeti

noncomputable section

theorem jcert6 : WJet1500.chkP (WJet1500.stepsFor ds (r 6)) (WJet1500.mono (ord 6)) (bs 6) = true ∧
    WJet1500.runP (WJet1500.stepsFor ds (r 6)) (WJet1500.mono (ord 6)) (bs 6) = jetLit 6 := by
  decide +kernel

end

end Paper60.SFScan.W128
