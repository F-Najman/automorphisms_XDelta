import Paper60.Level63SexticTowerCheck

/-! Exact integer substitution checks for the denominator-cleared chart. -/

namespace Paper60.Level63.QuotientPencil.Tower

/-- The base for the integer encoding of the polynomial coefficients. -/
def packingBase : ℤ := 10^160

/-- The power of the base used to separate exponents of the root variable. -/
def packedRoot : ℤ := packingBase^80

/-- The octic root equation evaluated in an arbitrary coefficient ring. -/
def integerOctic (z : ℤ) : ℤ :=
  z^8 - 3*z^7 + 4*z^6 - 3*z^5 + 3*z^4 - 3*z^3 + 4*z^2 - 3*z + 1

def PackedCheck (g i : Fin 2) : Prop :=
  ∀ j : Fin 3,
    (mapDifference packingBase packedRoot g i j).1 % integerOctic packedRoot = 0 ∧
    (mapDifference packingBase packedRoot g i j).2 % integerOctic packedRoot = 0

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem gen0_num : PackedCheck 0 0 := by
  unfold PackedCheck
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem gen0_den : PackedCheck 0 1 := by
  unfold PackedCheck
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem gen1_num : PackedCheck 1 0 := by
  unfold PackedCheck
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem gen1_den : PackedCheck 1 1 := by
  unfold PackedCheck
  decide +kernel

/-- All six coordinates vanish modulo the evaluated octic in each of the four substitutions. -/
theorem packed_checks (g i : Fin 2) : PackedCheck g i := by
  fin_cases g <;> fin_cases i
  · exact gen0_num
  · exact gen0_den
  · exact gen1_num
  · exact gen1_den

end Paper60.Level63.QuotientPencil.Tower
