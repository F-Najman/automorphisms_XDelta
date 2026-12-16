import CheckDeltaWeight

/-! # The uniform weak score bound, including 1080 and 1440 -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup
open scoped Classical

theorem perDelta_1080 (Δ : Subgroup (ZMod 1080)ˣ) (hs : (-1 : (ZMod 1080)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_weak (fs := [(2, 3), (3, 3), (5, 1)]) (by decide +kernel) Δ hs (by decide)

#print axioms perDelta_1080

theorem perDelta_1440 (Δ : Subgroup (ZMod 1440)ˣ) (hs : (-1 : (ZMod 1440)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_weak (fs := [(2, 5), (3, 2), (5, 1)]) (by decide +kernel) Δ hs (by decide)

#print axioms perDelta_1440

theorem perDelta_480 (Δ : Subgroup (ZMod 480)ˣ) (hs : (-1 : (ZMod 480)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_weak (fs := [(2, 5), (3, 1), (5, 1)]) (by decide +kernel) Δ hs (by decide)

#print axioms perDelta_480

theorem perDelta_640 (Δ : Subgroup (ZMod 640)ˣ) (hs : (-1 : (ZMod 640)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_weak (fs := [(2, 7), (5, 1)]) (by decide +kernel) Δ hs (by decide)

#print axioms perDelta_640

theorem perDelta_784 (Δ : Subgroup (ZMod 784)ˣ) (hs : (-1 : (ZMod 784)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_weak (fs := [(2, 4), (7, 2)]) (by decide +kernel) Δ hs (by decide)

#print axioms perDelta_784

theorem perDelta_800 (Δ : Subgroup (ZMod 800)ˣ) (hs : (-1 : (ZMod 800)ˣ) ∈ Δ) :
    perDelta Δ :=
  perDelta_of_weak (fs := [(2, 5), (5, 2)]) (by decide +kernel) Δ hs (by decide)

#print axioms perDelta_800

end Paper60.OggPort.Scan
