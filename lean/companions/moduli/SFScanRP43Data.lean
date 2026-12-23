import SFScanRBase

/-! # SFScanRP43Data: quaternary theta series of level 43 with counts to `q^111` (s2, generated)

Lattices of the definite quaternion algebra ramified at 43 (Brandt module, Sage); shell counts
certified by box enumeration (`CountedGram`, `decide +kernel`). Generator: s2/gen/brandt_scan.sage,
s2/gen/emit_brandt.py. -/

namespace Paper60.SFScan.RP43

open Paper60.SectionSeven.Brandt
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance fact_prime : Fact (Nat.Prime 43) := ⟨by norm_num⟩

def g0 : CountedGram 43 111 where
  G := !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 22, 0; 0, 1, 0, 22]
  symm := by decide
  even := by decide
  H := !![22, 0, -1, 0; 0, 22, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
  D := ![2, 2, 43/2, 43/2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![10, 10, 3, 3]
  counts := [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 8, 16, 16, 16, 16, 4, 32, 20, 0, 24, 16, 32, 8, 48, 12, 40, 32, 32, 24, 32, 8, 36, 16, 56, 16, 52, 8, 16, 16, 56, 16, 64, 4, 48, 40, 16, 48, 80, 20, 28, 16, 56, 64, 96, 32, 64, 64, 72, 32, 96, 56, 48, 64, 100, 48, 80, 56, 72, 80, 96, 16, 116, 8, 24, 96, 80, 64, 80, 48, 88, 52, 56, 88, 128, 80, 4, 48, 80, 24, 136, 64, 96, 80, 96, 64, 144, 48, 68, 88, 124, 64, 80, 104, 88, 96, 104, 32, 160, 80, 144, 128]
  hB := by decide
  hcounts := by decide +kernel

def g1 : CountedGram 43 111 where
  G := !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 12, 1; 2, 1, 1, 12]
  symm := by decide
  even := by decide
  H := !![12, 1, -1, -2; 1, 12, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
  D := ![4, 4, 43/4, 43/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![7, 7, 4, 4]
  counts := [1, 0, 4, 0, 4, 0, 8, 8, 4, 8, 16, 12, 16, 12, 8, 8, 20, 12, 20, 8, 24, 24, 16, 4, 32, 8, 24, 32, 32, 24, 48, 20, 36, 32, 40, 40, 52, 8, 32, 32, 40, 20, 48, 0, 48, 48, 48, 24, 80, 24, 60, 32, 56, 20, 64, 56, 80, 48, 48, 40, 96, 40, 48, 56, 68, 56, 72, 52, 72, 48, 64, 40, 116, 56, 72, 64, 80, 40, 88, 40, 120, 72, 72, 52, 128, 56, 4, 72, 112, 48, 128, 56, 96, 80, 96, 64, 144, 52, 100, 84, 124, 52, 120, 68, 120, 128, 120, 56, 160, 92, 104, 80]
  hB := by decide
  hcounts := by decide +kernel

def g2 : CountedGram 43 111 where
  G := !![6, 0, 2, -1; 0, 6, 1, 2; 2, 1, 8, 0; -1, 2, 0, 8]
  symm := by decide
  even := by decide
  H := !![8, 0, -2, 1; 0, 8, -1, -2; -2, -1, 6, 0; 1, -2, 0, 6]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 0, 1/3, -1/6; 0, 1, 1/6, 1/3; 0, 0, 1, 0; 0, 0, 0, 1]
  D := ![6, 6, 43/6, 43/6]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![6, 6, 5, 5]
  counts := [1, 0, 0, 4, 4, 4, 8, 4, 12, 8, 8, 4, 16, 4, 16, 16, 20, 4, 24, 16, 24, 16, 20, 20, 32, 24, 20, 16, 32, 12, 40, 20, 36, 28, 20, 24, 52, 32, 40, 36, 56, 28, 56, 0, 48, 44, 44, 24, 64, 40, 56, 52, 56, 28, 64, 36, 64, 40, 48, 32, 96, 28, 60, 60, 68, 44, 88, 28, 72, 52, 88, 48, 108, 44, 72, 68, 80, 60, 104, 48, 104, 72, 76, 36, 128, 60, 0, 72, 104, 60, 136, 68, 96, 68, 72, 72, 144, 60, 104, 92, 124, 60, 136, 44, 128, 104, 76, 72, 160, 44, 128, 80]
  hB := by decide
  hcounts := by decide +kernel

def g3 : CountedGram 43 111 where
  G := !![2, 1, 0, -1; 1, 8, -2, 0; 0, -2, 12, -3; -1, 0, -3, 12]
  symm := by decide
  even := by decide
  H := !![24, -3, 0, 2; -3, 6, 1, 0; 0, 1, 4, 1; 2, 0, 1, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 1/2, 0, -1/2; 0, 1, -4/15, 1/15; 0, 0, 1, -1/4; 0, 0, 0, 1]
  D := ![2, 15/2, 172/15, 43/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![11, 5, 4, 4]
  counts := [1, 2, 0, 0, 6, 0, 10, 4, 8, 8, 18, 10, 12, 4, 14, 22, 12, 10, 20, 8, 16, 18, 16, 12, 36, 28, 36, 28, 32, 12, 24, 16, 44, 20, 40, 26, 54, 20, 36, 40, 52, 28, 56, 0, 54, 40, 40, 34, 80, 24, 28, 44, 46, 30, 64, 28, 68, 52, 66, 22, 112, 40, 56, 60, 68, 68, 94, 38, 66, 60, 84, 40, 112, 40, 60, 52, 76, 56, 74, 38, 120, 56, 60, 68, 128, 76, 4, 78, 100, 44, 142, 64, 94, 76, 76, 76, 128, 62, 108, 92, 146, 50, 106, 66, 116, 108, 104, 46, 168, 72, 150, 92]
  hB := by decide
  hcounts := by decide +kernel

def grams : Fin 4 → CountedGram 43 111 := ![g0, g1, g2, g3]

end Paper60.SFScan.RP43
