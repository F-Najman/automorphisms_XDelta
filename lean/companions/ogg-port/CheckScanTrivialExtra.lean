import CheckScanTrivialHalf

/-! # Additional levels certified by the extra units -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Paper60.OggPort
open CMBridgeWork.DimensionBridge CongruenceSubgroup

theorem cm_trivial_225 :
    2 * Module.finrank ℂ (cmSubspace 225 1) + 1 < Analytic.genus (Gamma0 225) :=
  Trivial.half_bound 225 [(3, 2), (5, 2)] (by decide +kernel)

#print axioms cm_trivial_225

theorem cm_trivial_243 :
    2 * Module.finrank ℂ (cmSubspace 243 1) + 1 < Analytic.genus (Gamma0 243) :=
  Trivial.half_bound 243 [(3, 5)] (by decide +kernel)

#print axioms cm_trivial_243

theorem cm_trivial_324 :
    2 * Module.finrank ℂ (cmSubspace 324 1) + 1 < Analytic.genus (Gamma0 324) :=
  Trivial.half_bound 324 [(2, 2), (3, 4)] (by decide +kernel)

#print axioms cm_trivial_324

theorem cm_trivial_486 :
    2 * Module.finrank ℂ (cmSubspace 486 1) + 1 < Analytic.genus (Gamma0 486) :=
  Trivial.half_bound 486 [(2, 1), (3, 5)] (by decide +kernel)

#print axioms cm_trivial_486

theorem cm_trivial_576 :
    2 * Module.finrank ℂ (cmSubspace 576 1) + 1 < Analytic.genus (Gamma0 576) :=
  Trivial.half_bound 576 [(2, 6), (3, 2)] (by decide +kernel)

#print axioms cm_trivial_576

theorem cm_trivial_648 :
    2 * Module.finrank ℂ (cmSubspace 648 1) + 1 < Analytic.genus (Gamma0 648) :=
  Trivial.half_bound 648 [(2, 3), (3, 4)] (by decide +kernel)

#print axioms cm_trivial_648

theorem cm_trivial_675 :
    2 * Module.finrank ℂ (cmSubspace 675 1) + 1 < Analytic.genus (Gamma0 675) :=
  Trivial.half_bound 675 [(3, 3), (5, 2)] (by decide +kernel)

#print axioms cm_trivial_675

theorem cm_trivial_864 :
    2 * Module.finrank ℂ (cmSubspace 864 1) + 1 < Analytic.genus (Gamma0 864) :=
  Trivial.half_bound 864 [(2, 5), (3, 3)] (by decide +kernel)

#print axioms cm_trivial_864

theorem cm_trivial_972 :
    2 * Module.finrank ℂ (cmSubspace 972 1) + 1 < Analytic.genus (Gamma0 972) :=
  Trivial.half_bound 972 [(2, 2), (3, 5)] (by decide +kernel)

#print axioms cm_trivial_972

theorem cm_trivial_1024 :
    2 * Module.finrank ℂ (cmSubspace 1024 1) + 1 < Analytic.genus (Gamma0 1024) :=
  Trivial.half_bound 1024 [(2, 10)] (by decide +kernel)

#print axioms cm_trivial_1024

theorem cm_trivial_1152 :
    2 * Module.finrank ℂ (cmSubspace 1152 1) + 1 < Analytic.genus (Gamma0 1152) :=
  Trivial.half_bound 1152 [(2, 7), (3, 2)] (by decide +kernel)

#print axioms cm_trivial_1152

theorem cm_trivial_1296 :
    2 * Module.finrank ℂ (cmSubspace 1296 1) + 1 < Analytic.genus (Gamma0 1296) :=
  Trivial.half_bound 1296 [(2, 4), (3, 4)] (by decide +kernel)

#print axioms cm_trivial_1296

theorem cm_trivial_1728 :
    2 * Module.finrank ℂ (cmSubspace 1728 1) + 1 < Analytic.genus (Gamma0 1728) :=
  Trivial.half_bound 1728 [(2, 6), (3, 3)] (by decide +kernel)

#print axioms cm_trivial_1728

theorem cm_trivial_2304 :
    2 * Module.finrank ℂ (cmSubspace 2304 1) + 1 < Analytic.genus (Gamma0 2304) :=
  Trivial.half_bound 2304 [(2, 8), (3, 2)] (by decide +kernel)

#print axioms cm_trivial_2304

theorem cm_trivial_3456 :
    2 * Module.finrank ℂ (cmSubspace 3456 1) + 1 < Analytic.genus (Gamma0 3456) :=
  Trivial.half_bound 3456 [(2, 7), (3, 3)] (by decide +kernel)

#print axioms cm_trivial_3456

end Paper60.OggPort
