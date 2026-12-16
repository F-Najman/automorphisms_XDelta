import CheckEightCertificates
import CheckEightTraceOdd
import CheckEightTrace120
import CheckEightTrace192

/-! # Four levels with a strict trace and a subgroup-dependent CM bound

The trace is uniform. At each level the character calculation proves the
strict CM condition for all but one signed subgroup of genus at least two.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 25000000
set_option maxRecDepth 30000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Kernel
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical
variable {N : ℕ} [NeZero N] {m : ℕ}

open SectionSeven.Residual

def traceLevels : List ℕ := [69, 75, 120, 192]

def traceQuota (n : ℕ) : ℕ := countTable.getD (n - 13) 0 - 1

theorem traceQuota_spec :
    traceLevels.Nodup ∧ (traceLevels.map traceQuota).sum = 47 ∧
    (traceLevels.map quota).sum = 23 := by decide +kernel

theorem trace_levels (h : N ∈ traceLevels) : HasStrictTrace N := by
  simp only [traceLevels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact Source69T2.strictTrace69
  · exact Source75T2.strictTrace75
  · exact trace120
  · exact SmallTrace192.strictTrace192

theorem traceQuota_le (h : N ∈ traceLevels) :
    traceQuota N ≤ certifiedCount true N := by
  simp only [traceLevels, List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with rfl | rfl | rfl | rfl
  · exact certified_le (t := 0) (by decide) (by decide)
      (improve_sound [(3,1),(23,1)]) (by decide +kernel)
  · exact certified_le (t := 0) (by decide) (by decide)
      (improve_sound [(3,1),(5,2)]) (by decide +kernel)
  · exact certified_le (t := 0) (by decide) (by decide)
      (improve_sound [(2,3),(3,1),(5,1)]) (by decide +kernel)
  · exact certified_le (t := 6) (by decide) (by decide)
      (improve_sound [(2,6),(3,1)]) (by decide +kernel)

#print axioms traceQuota_spec
#print axioms trace_levels
#print axioms traceQuota_le
end Paper60.OggPort.Scan.Kernel
