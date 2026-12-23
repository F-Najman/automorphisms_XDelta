import PDAggregate
import PDLevel207
import PDLevel216
import PDLevel225
import PDLevel240
import PDLevel243
import PDLevel252
import PDLevel256
import PDLevel279
import PDLevel288
import PDLevel300
import PDLevel320
import PDLevel324
import PDLevel336
import PDLevel351
import PDLevel360
import PDLevel363
import PDLevel375
import PDLevel378
import PDLevel384
import PDLevel392
import PDLevel400
import PDLevel432
import PDLevel441
import PDLevel480
import PDLevel486
import PDLevel504
import PDLevel512
import PDLevel540
import PDLevel567
import PDLevel576
import PDLevel600
import PDLevel640
import PDLevel648
import PDLevel675
import PDLevel720
import PDLevel756
import PDLevel768
import PDLevel784
import PDLevel800
import PDLevel864
import PDLevel900
import PDLevel972
import PDLevel1024
import PDLevel1080
import PDLevel1152
import PDLevel1296
import PDLevel1440
import PDLevel1536
import PDLevel1728
import PDLevel2304
import PDLevel2592
import PDLevel3072
import PDLevel3456
import PDLevel4608
import PDLevel6912

set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8000

namespace Paper60.OggPort.Scan.Exact

/-- For each level, one entry per failure, recording its index. -/
def table : Records := [
  (207, []),
  (216, [4, 2, 2, 2]),
  (225, [4, 2]),
  (240, []),
  (243, [3]),
  (252, [2]),
  (256, [4, 2]),
  (279, []),
  (288, [4, 2, 2, 2]),
  (300, []),
  (320, [4, 2]),
  (324, [3, 2]),
  (336, []),
  (351, []),
  (360, [2]),
  (363, []),
  (375, []),
  (378, []),
  (384, [4, 2, 2]),
  (392, []),
  (400, []),
  (432, [4, 2, 2, 2]),
  (441, []),
  (480, []),
  (486, []),
  (504, []),
  (512, [2]),
  (540, []),
  (567, []),
  (576, [4, 2, 2, 2]),
  (600, []),
  (640, []),
  (648, [2]),
  (675, [4, 2]),
  (720, []),
  (756, []),
  (768, [4, 2, 2]),
  (784, []),
  (800, []),
  (864, [4, 2, 2, 2]),
  (900, []),
  (972, []),
  (1024, [2]),
  (1080, []),
  (1152, [4, 2, 2, 2]),
  (1296, [2]),
  (1440, []),
  (1536, [2]),
  (1728, [4, 2, 2, 2]),
  (2304, [4, 2, 2, 2]),
  (2592, [2]),
  (3072, []),
  (3456, [4, 2, 2, 2]),
  (4608, [2, 2]),
  (6912, [])]

theorem all_reports : Reports table :=
  (reports_cons Level207.result
    (reports_cons Level216.result
    (reports_cons Level225.result
    (reports_cons Level240.result
    (reports_cons Level243.result
    (reports_cons Level252.result
    (reports_cons Level256.result
    (reports_cons Level279.result
    (reports_cons Level288.result
    (reports_cons Level300.result
    (reports_cons Level320.result
    (reports_cons Level324.result
    (reports_cons Level336.result
    (reports_cons Level351.result
    (reports_cons Level360.result
    (reports_cons Level363.result
    (reports_cons Level375.result
    (reports_cons Level378.result
    (reports_cons Level384.result
    (reports_cons Level392.result
    (reports_cons Level400.result
    (reports_cons Level432.result
    (reports_cons Level441.result
    (reports_cons Level480.result
    (reports_cons Level486.result
    (reports_cons Level504.result
    (reports_cons Level512.result
    (reports_cons Level540.result
    (reports_cons Level567.result
    (reports_cons Level576.result
    (reports_cons Level600.result
    (reports_cons Level640.result
    (reports_cons Level648.result
    (reports_cons Level675.result
    (reports_cons Level720.result
    (reports_cons Level756.result
    (reports_cons Level768.result
    (reports_cons Level784.result
    (reports_cons Level800.result
    (reports_cons Level864.result
    (reports_cons Level900.result
    (reports_cons Level972.result
    (reports_cons Level1024.result
    (reports_cons Level1080.result
    (reports_cons Level1152.result
    (reports_cons Level1296.result
    (reports_cons Level1440.result
    (reports_cons Level1536.result
    (reports_cons Level1728.result
    (reports_cons Level2304.result
    (reports_cons Level2592.result
    (reports_cons Level3072.result
    (reports_cons Level3456.result
    (reports_cons Level4608.result
    (reports_cons Level6912.result
    reports_nil)))))))))))))))))))))))))))))))))))))))))))))))))))))))

/-- Proposition 6.10 and the index distribution of the 63 exceptions. -/
theorem proposition610 : Proposition610 := aggregate all_reports (by decide +kernel)

theorem checked_6912 : AllPass 6912 := pass_of_zero (Level6912.result 0)

theorem total_proper : (levels.map proper).sum = 1842 := by
  change ([proper 207, proper 216, proper 225, proper 240, proper 243, proper 252, proper 256, proper 279, proper 288, proper 300, proper 320, proper 324, proper 336, proper 351, proper 360, proper 363, proper 375, proper 378, proper 384, proper 392, proper 400, proper 432, proper 441, proper 480, proper 486, proper 504, proper 512, proper 540, proper 567, proper 576, proper 600, proper 640, proper 648, proper 675, proper 720, proper 756, proper 768, proper 784, proper 800, proper 864, proper 900, proper 972, proper 1024, proper 1080, proper 1152, proper 1296, proper 1440, proper 1536, proper 1728, proper 2304, proper 2592, proper 3072, proper 3456, proper 4608, proper 6912] : List ℕ).sum = 1842
  simp only [Level207.size,
    Level216.size,
    Level225.size,
    Level240.size,
    Level243.size,
    Level252.size,
    Level256.size,
    Level279.size,
    Level288.size,
    Level300.size,
    Level320.size,
    Level324.size,
    Level336.size,
    Level351.size,
    Level360.size,
    Level363.size,
    Level375.size,
    Level378.size,
    Level384.size,
    Level392.size,
    Level400.size,
    Level432.size,
    Level441.size,
    Level480.size,
    Level486.size,
    Level504.size,
    Level512.size,
    Level540.size,
    Level567.size,
    Level576.size,
    Level600.size,
    Level640.size,
    Level648.size,
    Level675.size,
    Level720.size,
    Level756.size,
    Level768.size,
    Level784.size,
    Level800.size,
    Level864.size,
    Level900.size,
    Level972.size,
    Level1024.size,
    Level1080.size,
    Level1152.size,
    Level1296.size,
    Level1440.size,
    Level1536.size,
    Level1728.size,
    Level2304.size,
    Level2592.size,
    Level3072.size,
    Level3456.size,
    Level4608.size,
    Level6912.size]
  rfl

#print axioms proposition610
#print axioms checked_6912
#print axioms total_proper

end Paper60.OggPort.Scan.Exact
