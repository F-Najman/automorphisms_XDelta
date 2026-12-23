import SFScanRBase

/-! # SFScanRP61Data: quaternary theta series of level 61 with counts to `q^148` (s2, generated)

Lattices of the definite quaternion algebra ramified at 61 (Brandt module, Sage); shell counts
certified by box enumeration (`CountedGram`, `decide +kernel`). Generator: s2/gen/brandt_scan.sage,
s2/gen/emit_brandt.py. -/

namespace Paper60.SFScan.RP61

open Paper60.SectionSeven.Brandt
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance fact_prime : Fact (Nat.Prime 61) := ⟨by norm_num⟩

def g0 : CountedGram 61 148 where
  G := !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 16, 1; -1, -2, 1, 32]
  symm := by decide
  even := by decide
  H := !![32, 1, 2, 1; 1, 16, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
  D := ![2, 4, 61/4, 61/2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![12, 8, 4, 3]
  counts := [1, 2, 2, 4, 2, 0, 4, 0, 6, 10, 4, 12, 4, 4, 8, 4, 14, 8, 18, 4, 20, 4, 20, 12, 20, 14, 16, 24, 28, 16, 28, 12, 26, 28, 24, 28, 26, 8, 28, 28, 40, 12, 36, 12, 32, 16, 28, 24, 60, 22, 34, 32, 32, 20, 56, 16, 52, 8, 40, 40, 84, 2, 28, 24, 42, 28, 52, 32, 48, 44, 60, 36, 70, 24, 48, 56, 76, 24, 76, 44, 64, 50, 48, 24, 108, 36, 52, 56, 72, 28, 92, 40, 64, 64, 64, 60, 116, 52, 66, 84, 82, 40, 88, 44, 76, 100, 60, 48, 104, 52, 72, 32, 88, 36, 80, 56, 80, 84, 72, 52, 156, 70, 2, 44, 76, 76, 120, 44, 86, 64, 112, 52, 100, 84, 72, 72, 104, 56, 116, 56, 120, 96, 100, 60, 182, 60, 84, 104, 128]
  hB := by decide
  hcounts := by decide +kernel

def g1 : CountedGram 61 148 where
  G := !![4, 1, 0, -1; 1, 8, -1, 0; 0, -1, 8, -2; -1, 0, -2, 16]
  symm := by decide
  even := by decide
  H := !![16, -2, 0, 1; -2, 8, 1, 0; 0, 1, 8, 1; 1, 0, 1, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 1/4, 0, -1/4; 0, 1, -4/31, 1/31; 0, 0, 1, -1/4; 0, 0, 0, 1]
  D := ![4, 31/4, 244/31, 61/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![8, 6, 6, 4]
  counts := [1, 0, 2, 0, 4, 2, 4, 4, 6, 4, 8, 4, 12, 6, 10, 12, 12, 8, 14, 12, 14, 16, 18, 8, 24, 10, 12, 16, 20, 12, 32, 8, 22, 12, 20, 16, 40, 20, 28, 24, 32, 18, 40, 20, 40, 38, 30, 20, 48, 22, 38, 28, 38, 20, 48, 28, 46, 36, 36, 16, 64, 0, 36, 48, 48, 42, 52, 20, 52, 36, 58, 32, 82, 30, 48, 48, 56, 42, 68, 24, 82, 44, 56, 40, 84, 48, 48, 44, 74, 40, 92, 48, 68, 52, 52, 40, 100, 40, 62, 56, 86, 40, 84, 44, 88, 68, 64, 44, 120, 46, 86, 68, 104, 42, 92, 56, 88, 66, 78, 60, 140, 58, 2, 72, 84, 62, 126, 56, 106, 76, 96, 52, 136, 56, 82, 104, 112, 46, 116, 56, 140, 72, 92, 64, 152, 76, 92, 92, 104]
  hB := by decide
  hcounts := by decide +kernel

def g2 : CountedGram 61 148 where
  G := !![8, -3, -1, -3; -3, 8, 3, 1; -1, 3, 10, -3; -3, 1, -3, 10]
  symm := by decide
  even := by decide
  H := !![10, 3, 1, 3; 3, 10, -3, -1; 1, -3, 8, 3; 3, -1, 3, 8]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, -3/8, -1/8, -3/8; 0, 1, 21/55, -1/55; 0, 0, 1, -3/8; 0, 0, 0, 1]
  D := ![8, 55/8, 488/55, 61/8]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![6, 6, 6, 6]
  counts := [1, 0, 0, 0, 4, 6, 4, 6, 8, 0, 6, 2, 16, 2, 10, 16, 8, 4, 16, 12, 14, 20, 10, 10, 28, 14, 22, 8, 18, 8, 28, 16, 24, 12, 24, 14, 44, 20, 24, 16, 38, 26, 40, 16, 38, 38, 26, 8, 40, 18, 34, 24, 42, 24, 48, 42, 46, 48, 36, 22, 56, 0, 36, 54, 60, 26, 56, 30, 52, 36, 54, 24, 80, 38, 48, 48, 44, 50, 68, 26, 74, 48, 46, 40, 76, 40, 60, 40, 78, 44, 102, 46, 70, 48, 64, 36, 92, 24, 74, 42, 90, 36, 88, 44, 78, 60, 64, 52, 120, 38, 86, 80, 106, 58, 104, 66, 88, 74, 58, 60, 140, 42, 0, 88, 96, 54, 130, 48, 104, 72, 114, 60, 156, 48, 74, 104, 104, 62, 112, 54, 146, 56, 84, 58, 152, 76, 86, 80, 92]
  hB := by decide
  hcounts := by decide +kernel

def g3 : CountedGram 61 148 where
  G := !![6, -1, -1, -3; -1, 6, 3, 0; -1, 3, 12, 2; -3, 0, 2, 12]
  symm := by decide
  even := by decide
  H := !![12, 2, 0, 3; 2, 12, -3, 1; 0, -3, 6, -1; 3, 1, -1, 6]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, -1/6, -1/6, -1/2; 0, 1, 17/35, -3/35; 0, 0, 1, 1/6; 0, 0, 0, 1]
  D := ![6, 35/6, 366/35, 61/6]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![7, 7, 5, 5]
  counts := [1, 0, 0, 4, 0, 2, 8, 2, 4, 8, 10, 2, 12, 10, 10, 4, 16, 8, 16, 0, 22, 8, 6, 10, 24, 14, 22, 16, 26, 12, 24, 20, 32, 32, 20, 22, 32, 8, 12, 20, 38, 10, 36, 20, 18, 26, 30, 24, 52, 30, 42, 32, 46, 24, 40, 30, 50, 32, 32, 26, 68, 0, 56, 34, 56, 30, 76, 34, 48, 40, 58, 20, 76, 26, 36, 48, 48, 34, 56, 42, 70, 56, 46, 24, 96, 44, 56, 56, 62, 28, 90, 42, 66, 40, 56, 64, 96, 40, 78, 74, 90, 48, 88, 32, 90, 88, 72, 28, 96, 38, 102, 56, 94, 50, 112, 54, 76, 74, 74, 56, 144, 38, 0, 60, 108, 58, 122, 52, 108, 64, 86, 48, 144, 76, 98, 96, 108, 66, 116, 58, 126, 88, 64, 90, 168, 72, 90, 88, 104]
  hB := by decide
  hcounts := by decide +kernel

def g4 : CountedGram 61 148 where
  G := !![2, -1, 0, 0; -1, 12, -4, -1; 0, -4, 12, 3; 0, -1, 3, 16]
  symm := by decide
  even := by decide
  H := !![32, 3, 1, 0; 3, 6, 2, 0; 1, 2, 6, -1; 0, 0, -1, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, -1/2, 0, 0; 0, 1, -8/23, -2/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
  D := ![2, 23/2, 244/23, 61/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![12, 5, 5, 4]
  counts := [1, 2, 0, 0, 2, 0, 6, 4, 10, 6, 8, 2, 12, 4, 8, 16, 10, 10, 16, 4, 20, 10, 20, 2, 18, 18, 18, 20, 22, 6, 22, 14, 20, 30, 20, 18, 34, 22, 30, 20, 30, 24, 40, 6, 40, 24, 36, 20, 52, 14, 30, 20, 36, 28, 48, 44, 52, 36, 44, 40, 64, 0, 32, 40, 58, 24, 44, 24, 46, 58, 60, 22, 78, 20, 40, 44, 64, 32, 74, 38, 72, 38, 42, 36, 94, 26, 64, 60, 60, 32, 100, 44, 76, 56, 60, 60, 114, 24, 76, 58, 82, 38, 96, 48, 80, 86, 56, 48, 108, 28, 64, 40, 96, 48, 84, 88, 90, 80, 56, 60, 166, 70, 2, 56, 86, 68, 124, 52, 98, 84, 116, 40, 118, 62, 80, 76, 116, 68, 96, 44, 136, 68, 100, 54, 166, 86, 96, 104, 102]
  hB := by decide
  hcounts := by decide +kernel

def grams : Fin 5 → CountedGram 61 148 := ![g0, g1, g2, g3, g4]

end Paper60.SFScan.RP61
