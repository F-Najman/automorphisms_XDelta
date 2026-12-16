import CheckScanTrivialScore

/-! # CM dimension tests at individual levels for the trivial character -/

set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Paper60.OggPort
open CMBridgeWork.DimensionBridge CongruenceSubgroup

theorem cm_trivial_207 :
    2 * Module.finrank ℂ (cmSubspace 207 1) + 1 < Analytic.genus (Gamma0 207) :=
  Trivial.cm_bound 207 [(3, 2), (23, 1)] (by decide +kernel)

#print axioms cm_trivial_207

theorem cm_trivial_240 :
    2 * Module.finrank ℂ (cmSubspace 240 1) + 1 < Analytic.genus (Gamma0 240) :=
  Trivial.cm_bound 240 [(2, 4), (3, 1), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_240

theorem cm_trivial_252 :
    2 * Module.finrank ℂ (cmSubspace 252 1) + 1 < Analytic.genus (Gamma0 252) :=
  Trivial.cm_bound 252 [(2, 2), (3, 2), (7, 1)] (by decide +kernel)

#print axioms cm_trivial_252

theorem cm_trivial_279 :
    2 * Module.finrank ℂ (cmSubspace 279 1) + 1 < Analytic.genus (Gamma0 279) :=
  Trivial.cm_bound 279 [(3, 2), (31, 1)] (by decide +kernel)

#print axioms cm_trivial_279

theorem cm_trivial_300 :
    2 * Module.finrank ℂ (cmSubspace 300 1) + 1 < Analytic.genus (Gamma0 300) :=
  Trivial.cm_bound 300 [(2, 2), (3, 1), (5, 2)] (by decide +kernel)

#print axioms cm_trivial_300

theorem cm_trivial_320 :
    2 * Module.finrank ℂ (cmSubspace 320 1) + 1 < Analytic.genus (Gamma0 320) :=
  Trivial.cm_bound 320 [(2, 6), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_320

theorem cm_trivial_336 :
    2 * Module.finrank ℂ (cmSubspace 336 1) + 1 < Analytic.genus (Gamma0 336) :=
  Trivial.cm_bound 336 [(2, 4), (3, 1), (7, 1)] (by decide +kernel)

#print axioms cm_trivial_336

theorem cm_trivial_351 :
    2 * Module.finrank ℂ (cmSubspace 351 1) + 1 < Analytic.genus (Gamma0 351) :=
  Trivial.cm_bound 351 [(3, 3), (13, 1)] (by decide +kernel)

#print axioms cm_trivial_351

theorem cm_trivial_360 :
    2 * Module.finrank ℂ (cmSubspace 360 1) + 1 < Analytic.genus (Gamma0 360) :=
  Trivial.cm_bound 360 [(2, 3), (3, 2), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_360

theorem cm_trivial_363 :
    2 * Module.finrank ℂ (cmSubspace 363 1) + 1 < Analytic.genus (Gamma0 363) :=
  Trivial.cm_bound 363 [(3, 1), (11, 2)] (by decide +kernel)

#print axioms cm_trivial_363

theorem cm_trivial_375 :
    2 * Module.finrank ℂ (cmSubspace 375 1) + 1 < Analytic.genus (Gamma0 375) :=
  Trivial.cm_bound 375 [(3, 1), (5, 3)] (by decide +kernel)

#print axioms cm_trivial_375

theorem cm_trivial_378 :
    2 * Module.finrank ℂ (cmSubspace 378 1) + 1 < Analytic.genus (Gamma0 378) :=
  Trivial.cm_bound 378 [(2, 1), (3, 3), (7, 1)] (by decide +kernel)

#print axioms cm_trivial_378

theorem cm_trivial_384 :
    2 * Module.finrank ℂ (cmSubspace 384 1) + 1 < Analytic.genus (Gamma0 384) :=
  Trivial.cm_bound 384 [(2, 7), (3, 1)] (by decide +kernel)

#print axioms cm_trivial_384

theorem cm_trivial_392 :
    2 * Module.finrank ℂ (cmSubspace 392 1) + 1 < Analytic.genus (Gamma0 392) :=
  Trivial.cm_bound 392 [(2, 3), (7, 2)] (by decide +kernel)

#print axioms cm_trivial_392

theorem cm_trivial_400 :
    2 * Module.finrank ℂ (cmSubspace 400 1) + 1 < Analytic.genus (Gamma0 400) :=
  Trivial.cm_bound 400 [(2, 4), (5, 2)] (by decide +kernel)

#print axioms cm_trivial_400

theorem cm_trivial_441 :
    2 * Module.finrank ℂ (cmSubspace 441 1) + 1 < Analytic.genus (Gamma0 441) :=
  Trivial.cm_bound 441 [(3, 2), (7, 2)] (by decide +kernel)

#print axioms cm_trivial_441

theorem cm_trivial_480 :
    2 * Module.finrank ℂ (cmSubspace 480 1) + 1 < Analytic.genus (Gamma0 480) :=
  Trivial.cm_bound 480 [(2, 5), (3, 1), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_480

theorem cm_trivial_640 :
    2 * Module.finrank ℂ (cmSubspace 640 1) + 1 < Analytic.genus (Gamma0 640) :=
  Trivial.cm_bound 640 [(2, 7), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_640

theorem cm_trivial_720 :
    2 * Module.finrank ℂ (cmSubspace 720 1) + 1 < Analytic.genus (Gamma0 720) :=
  Trivial.cm_bound 720 [(2, 4), (3, 2), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_720

theorem cm_trivial_756 :
    2 * Module.finrank ℂ (cmSubspace 756 1) + 1 < Analytic.genus (Gamma0 756) :=
  Trivial.cm_bound 756 [(2, 2), (3, 3), (7, 1)] (by decide +kernel)

#print axioms cm_trivial_756

theorem cm_trivial_768 :
    2 * Module.finrank ℂ (cmSubspace 768 1) + 1 < Analytic.genus (Gamma0 768) :=
  Trivial.cm_bound 768 [(2, 8), (3, 1)] (by decide +kernel)

#print axioms cm_trivial_768

theorem cm_trivial_784 :
    2 * Module.finrank ℂ (cmSubspace 784 1) + 1 < Analytic.genus (Gamma0 784) :=
  Trivial.cm_bound 784 [(2, 4), (7, 2)] (by decide +kernel)

#print axioms cm_trivial_784

theorem cm_trivial_800 :
    2 * Module.finrank ℂ (cmSubspace 800 1) + 1 < Analytic.genus (Gamma0 800) :=
  Trivial.cm_bound 800 [(2, 5), (5, 2)] (by decide +kernel)

#print axioms cm_trivial_800

theorem cm_trivial_900 :
    2 * Module.finrank ℂ (cmSubspace 900 1) + 1 < Analytic.genus (Gamma0 900) :=
  Trivial.cm_bound 900 [(2, 2), (3, 2), (5, 2)] (by decide +kernel)

#print axioms cm_trivial_900

theorem cm_trivial_1080 :
    2 * Module.finrank ℂ (cmSubspace 1080 1) + 1 < Analytic.genus (Gamma0 1080) :=
  Trivial.cm_bound 1080 [(2, 3), (3, 3), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_1080

theorem cm_trivial_1440 :
    2 * Module.finrank ℂ (cmSubspace 1440 1) + 1 < Analytic.genus (Gamma0 1440) :=
  Trivial.cm_bound 1440 [(2, 5), (3, 2), (5, 1)] (by decide +kernel)

#print axioms cm_trivial_1440

theorem cm_trivial_1536 :
    2 * Module.finrank ℂ (cmSubspace 1536 1) + 1 < Analytic.genus (Gamma0 1536) :=
  Trivial.cm_bound 1536 [(2, 9), (3, 1)] (by decide +kernel)

#print axioms cm_trivial_1536

theorem cm_trivial_2592 :
    2 * Module.finrank ℂ (cmSubspace 2592 1) + 1 < Analytic.genus (Gamma0 2592) :=
  Trivial.cm_bound 2592 [(2, 5), (3, 4)] (by decide +kernel)

#print axioms cm_trivial_2592

theorem cm_trivial_3072 :
    2 * Module.finrank ℂ (cmSubspace 3072 1) + 1 < Analytic.genus (Gamma0 3072) :=
  Trivial.cm_bound 3072 [(2, 10), (3, 1)] (by decide +kernel)

#print axioms cm_trivial_3072

theorem cm_trivial_4608 :
    2 * Module.finrank ℂ (cmSubspace 4608 1) + 1 < Analytic.genus (Gamma0 4608) :=
  Trivial.cm_bound 4608 [(2, 9), (3, 2)] (by decide +kernel)

#print axioms cm_trivial_4608

theorem cm_trivial_6912 :
    2 * Module.finrank ℂ (cmSubspace 6912 1) + 1 < Analytic.genus (Gamma0 6912) :=
  Trivial.cm_bound 6912 [(2, 8), (3, 3)] (by decide +kernel)

#print axioms cm_trivial_6912

end Paper60.OggPort
