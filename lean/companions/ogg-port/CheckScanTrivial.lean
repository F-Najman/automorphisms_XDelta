import CheckRibetComplete
import Paper60.CharacterHeckeWork.CM630.Result
import Paper60.CharacterHeckeWork.CM840.Result

/-! # Trivial-character CM bounds from the character counts

The proved Ribet count discharges the input in the individual numerical
certificates. These bounds concern the actual CM subspaces of cusp forms.
-/

set_option autoImplicit false
namespace Paper60.OggPort
open CMBridgeWork.DimensionBridge CharacterHeckeWork CongruenceSubgroup

theorem cm_trivial_504 :
    2 * Module.finrank ℂ (cmSubspace 504 1) + 1 < Analytic.genus (Gamma0 504) :=
  CMScore504.cm504_endpoint_of_ribet Ribet.count

#print axioms cm_trivial_504

theorem cm_trivial_540 :
    2 * Module.finrank ℂ (cmSubspace 540 1) + 1 < Analytic.genus (Gamma0 540) :=
  CM540.endpoint_of_ribet Ribet.count

#print axioms cm_trivial_540

theorem cm_trivial_567 :
    2 * Module.finrank ℂ (cmSubspace 567 1) + 1 < Analytic.genus (Gamma0 567) :=
  CM567.endpoint_of_ribet Ribet.count

#print axioms cm_trivial_567

theorem cm_trivial_600 :
    2 * Module.finrank ℂ (cmSubspace 600 1) + 1 < Analytic.genus (Gamma0 600) :=
  CM600.endpoint_of_ribet Ribet.count

#print axioms cm_trivial_600

theorem cm_trivial_630 :
    2 * Module.finrank ℂ (cmSubspace 630 1) + 1 < Analytic.genus (Gamma0 630) :=
  CM630.endpoint_of_ribet Ribet.count

#print axioms cm_trivial_630

theorem cm_trivial_840 :
    2 * Module.finrank ℂ (cmSubspace 840 1) + 1 < Analytic.genus (Gamma0 840) :=
  CM840.endpoint_of_ribet Ribet.count

#print axioms cm_trivial_840

end Paper60.OggPort
