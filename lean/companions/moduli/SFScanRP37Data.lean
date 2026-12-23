import SFScanRBase

/-! # SFScanRP37Data: quaternary theta series of level 37 with counts to `q^62` (s2, generated)

Lattices of the definite quaternion algebra ramified at 37 (Brandt module, Sage); shell counts
certified by box enumeration (`CountedGram`, `decide +kernel`). Generator: s2/gen/brandt_scan.sage,
s2/gen/emit_brandt.py. -/

namespace Paper60.SFScan.RP37

open Paper60.SectionSeven.Brandt
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance fact_prime : Fact (Nat.Prime 37) := ⟨by norm_num⟩

def g0 : CountedGram 37 62 where
  G := !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 10, 1; -1, -2, 1, 20]
  symm := by decide
  even := by decide
  H := !![20, 1, 2, 1; 1, 10, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
  D := ![2, 4, 37/4, 37/2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![8, 5, 3, 2]
  counts := [1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16, 4, 16, 16, 26, 20, 26, 16, 28, 20, 24, 24, 40, 14, 28, 20, 40, 12, 48, 16, 42, 36, 36, 32, 66, 2, 40, 32, 60, 16, 64, 40, 48, 52, 48, 36, 88, 30, 62, 56, 76, 32, 80, 48, 80, 56, 60, 56, 112, 52, 64]
  hB := by decide
  hcounts := by decide +kernel

def g1 : CountedGram 37 62 where
  G := !![4, 1, -1, -1; 1, 6, -3, -1; -1, -3, 8, -1; -1, -1, -1, 10]
  symm := by decide
  even := by decide
  H := !![10, -1, 1, 1; -1, 8, 3, 1; 1, 3, 6, 1; 1, 1, 1, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 1/4, -1/4, -1/4; 0, 1, -11/23, -3/23; 0, 0, 1, -1/4; 0, 0, 0, 1]
  D := ![4, 23/4, 148/23, 37/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![5, 5, 4, 3]
  counts := [1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20, 12, 16, 16, 18, 8, 26, 12, 28, 22, 24, 12, 40, 24, 28, 30, 36, 24, 48, 24, 42, 30, 36, 32, 58, 0, 40, 40, 60, 34, 64, 24, 60, 52, 48, 30, 80, 42, 62, 44, 60, 38, 80, 48, 80, 52, 60, 32, 112, 36, 64]
  hB := by decide
  hcounts := by decide +kernel

def g2 : CountedGram 37 62 where
  G := !![2, -1, -1, 0; -1, 8, 4, -1; -1, 4, 12, 2; 0, -1, 2, 10]
  symm := by decide
  even := by decide
  H := !![20, 2, 1, 0; 2, 6, -2, 1; 1, -2, 4, -1; 0, 1, -1, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, -1/2, -1/2, 0; 0, 1, 7/15, -2/15; 0, 0, 1, 1/4; 0, 0, 0, 1]
  D := ![2, 15/2, 148/15, 37/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![8, 4, 3, 3]
  counts := [1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12, 6, 18, 22, 18, 14, 14, 14, 24, 24, 34, 20, 40, 18, 32, 16, 36, 24, 36, 16, 50, 48, 36, 34, 74, 0, 40, 42, 60, 16, 58, 34, 44, 40, 44, 24, 96, 30, 64, 50, 64, 36, 98, 58, 80, 54, 48, 52, 124, 36, 72]
  hB := by decide
  hcounts := by decide +kernel

def grams : Fin 3 → CountedGram 37 62 := ![g0, g1, g2]

end Paper60.SFScan.RP37
