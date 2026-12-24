import SFScanRBase

/-! # SFScanR373TData: quaternary theta series of level 37 with counts to `q^124` (s2, generated)

Lattices of the definite quaternion algebra ramified at 37 (Brandt module, Sage); shell counts
certified by box enumeration (`CountedGram`, `decide +kernel`). Generator: s2/gen/brandt_scan.sage,
s2/gen/emit_brandt.py. -/

namespace Paper60.SFScan.R373T

open Paper60.SectionSeven.Brandt
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance fact_prime : Fact (Nat.Prime 37) := ⟨by norm_num⟩

def g0 : CountedGram 37 124 where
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
  B := ![11, 8, 5, 3]
  counts := [1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16, 4, 16, 16, 26, 20, 26, 16, 28, 20, 24, 24, 40, 14, 28, 20, 40, 12, 48, 16, 42, 36, 36, 32, 66, 2, 40, 32, 60, 16, 64, 40, 48, 52, 48, 36, 88, 30, 62, 56, 76, 32, 80, 48, 80, 56, 60, 56, 112, 52, 64, 72, 74, 56, 96, 40, 68, 72, 96, 28, 130, 64, 2, 76, 88, 60, 112, 40, 124, 82, 84, 68, 152, 72, 88, 72, 120, 68, 156, 80, 96, 80, 96, 80, 168, 76, 114, 96, 158, 72, 144, 64, 140, 128, 108, 88, 200, 76, 144, 4, 160, 68, 160, 96, 156, 132, 120, 88, 240, 86, 124, 100, 160]
  hB := by decide
  hcounts := by decide +kernel

def g1 : CountedGram 37 124 where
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
  B := ![8, 7, 6, 5]
  counts := [1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20, 12, 16, 16, 18, 8, 26, 12, 28, 22, 24, 12, 40, 24, 28, 30, 36, 24, 48, 24, 42, 30, 36, 32, 58, 0, 40, 40, 60, 34, 64, 24, 60, 52, 48, 30, 80, 42, 62, 44, 60, 38, 80, 48, 80, 52, 60, 32, 112, 36, 64, 68, 90, 56, 96, 48, 92, 60, 96, 58, 130, 42, 2, 86, 96, 66, 112, 60, 124, 80, 84, 50, 148, 72, 88, 84, 120, 56, 156, 72, 120, 88, 96, 80, 168, 60, 114, 108, 138, 66, 144, 72, 140, 128, 108, 64, 180, 72, 144, 2, 168, 80, 160, 96, 132, 116, 120, 100, 240, 90, 124, 118, 144]
  hB := by decide
  hcounts := by decide +kernel

def g2 : CountedGram 37 124 where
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
  B := ![11, 6, 5, 5]
  counts := [1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12, 6, 18, 22, 18, 14, 14, 14, 24, 24, 34, 20, 40, 18, 32, 16, 36, 24, 36, 16, 50, 48, 36, 34, 74, 0, 40, 42, 60, 16, 58, 34, 44, 40, 44, 24, 96, 30, 64, 50, 64, 36, 98, 58, 80, 54, 48, 52, 124, 36, 72, 64, 74, 60, 66, 52, 80, 60, 92, 52, 130, 52, 4, 84, 92, 68, 100, 54, 132, 90, 102, 44, 156, 72, 84, 60, 120, 66, 180, 78, 112, 96, 114, 80, 144, 72, 126, 72, 146, 72, 144, 86, 140, 122, 106, 64, 172, 58, 124, 6, 168, 56, 160, 92, 156, 112, 104, 94, 240, 102, 140, 136, 144]
  hB := by decide
  hcounts := by decide +kernel

def grams : Fin 3 → CountedGram 37 124 := ![g0, g1, g2]

end Paper60.SFScan.R373T
