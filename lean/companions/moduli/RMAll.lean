import RMTable2
import RMScanExceptional
import RMSec7Extra
import RMSec7G4608Gen
import RMRemarkR3c
import RMMisc
import RMCount400

/-! # Paper 60 · remaining mathematics (coordinator umbrella)

Single import sink of the remaining-mathematics package (22 Dec 2026, Claude Opus 5.5 coordinator and workers
r1–r3). Manuscript `~/overleaf_automorphisms_X1/main.tex` at `fd7834f`. See `../FINAL.md` and `../NOTE.md`.
The release copy omits `RMSec7PD4608` (`Paper60.RMSec7.fails_4608_iff`), which reads two private constants of
`PDLevel4608` by their internal names; see `lean/notes/2026-12-22-remaining-mathematics.md`.

* Table 2 (§10, l. 682–684, 750, 796, 839–860): `Paper60.RMTable2.table2`, `table2_marked`, `isTable2Curve_iff`,
  `card_table2Curves`, `index_mul_sDelta_all`, `hDeltaCount_sum`.
* Lemma 10.3 (l. 733–745): `Paper60.RMLemma103.lemma_10_3`.
* §§7–8 scan statistics (l. 574–585): `Paper60.RMScan.count_1449`, `count_1362`, `levels_37_63_108`,
  `not_prop41_of_exceptional`, `printed_no_gonality`; §7 numbers `Paper60.RMSec7.*`.
* Remarks 8.3, 9.3, 8.1: `Paper60.RMRemark83.*`, `Paper60.RMRemark93.remark93_reduction`,
  `Paper60.RMRemark93Fricke.remark93_marked_cusps`, `Paper60.RMRemark81.*`.
* Count of curves with N ≤ 400 and g ≥ 2 (l. 796): `Paper60.RMCount400.result_400` (= 4397).
* Inventory gaps: `Paper60.RMMisc.*` (Remarks 9.2, 10.7; introduction l. 110, 112, 128; §10 l. 686).
-/

#print axioms Paper60.RMTable2.table2
#print axioms Paper60.RMTable2.table2_marked
#print axioms Paper60.RMTable2.isTable2Curve_iff
#print axioms Paper60.RMTable2.card_table2Curves
#print axioms Paper60.RMTable2.index_mul_sDelta_all
#print axioms Paper60.RMTable2.hDeltaCount_sum
#print axioms Paper60.RMLemma103.lemma_10_3
#print axioms Paper60.RMScan.count_1449
#print axioms Paper60.RMScan.count_1362
#print axioms Paper60.RMScan.levels_37_63_108
#print axioms Paper60.RMScan.not_prop41_of_exceptional
#print axioms Paper60.RMScan.printed_no_gonality
#print axioms Paper60.RMScan.prop41_outside_printed
#print axioms Paper60.RMSec7.prop71a
#print axioms Paper60.RMSec7.prop71b
#print axioms Paper60.RMSec7.prop71c
#print axioms Paper60.RMSec7.prop71b_levels
#print axioms Paper60.RMSec7.prop71c_levels
#print axioms Paper60.RMSec7.exactLevels_printed
#print axioms Paper60.RMSec7.lemma72a
#print axioms Paper60.RMSec7.lemma72b
#print axioms Paper60.RMSec7.lemma72b_count
#print axioms Paper60.RMSec7.lemma72c
#print axioms Paper60.RMSec7.lemma72_2743
#print axioms Paper60.RMSec7.remark_six
#print axioms Paper60.RMSec7.remark_19
#print axioms Paper60.RMSec7.genus_X0_6912
#print axioms Paper60.RMSec7.cm_X0_6912_le
#print axioms Paper60.RMSec7.subgroup_4608_a
#print axioms Paper60.RMSec7.subgroup_4608_b
#print axioms Paper60.RMRemark83.card_centralizer_t4
#print axioms Paper60.RMRemark83.card_centralizer_y2
#print axioms Paper60.RMRemark83.remark83_level128
#print axioms Paper60.RMRemark93.remark93_reduction
#print axioms Paper60.RMRemark93.remark93_reduction_3_5_7_11_13
#print axioms Paper60.RMRemark93Fricke.fricke_descends
#print axioms Paper60.RMRemark93Fricke.remark93_marked_cusps
#print axioms Paper60.RMRemark81.conj_49
#print axioms Paper60.RMRemark81.conj_50
#print axioms Paper60.RMRemark81.aut_49_50
#print axioms Paper60.RMMisc.remark92_marked
#print axioms Paper60.RMMisc.remark107_fourier
#print axioms Paper60.RMMisc.remark107_marked
#print axioms Paper60.RMMisc.all_modular_of_genus_ge_11
#print axioms Paper60.RMMisc.optimal_108
#print axioms Paper60.RMMisc.intro_order_formula
#print axioms Paper60.RMMisc.five_marked
#print axioms Paper60.RMMisc.all_lift_37
#print axioms Paper60.RMCount400.result_201_400
#print axioms Paper60.RMCount400.result_400
