import SFScanRBase
import Paper60.OpusBases.X57.Data

/-! # SFScanRE57Data: Eichler-order theta series of level 57 with counts to `q^185` (s2, generated)

The six lattices of `OpusBases.X57.Data` (Eichler order of level 3 in the algebra ramified at 19, ∞; same Gram
matrices, isometry certificates reused), shell counts recertified to `q^K` by box enumeration.
Generator: s2/gen/eich57.sage,
s2/gen/emit_brandt.py. -/

namespace Paper60.SFScan.RE57

open Paper60.SectionSeven.Brandt
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

instance neZero : NeZero 57 := ⟨by norm_num⟩

def g0 : CountedLevelGram 57 185 where
  G := !![2, 0, -1, -1; 0, 10, 1, 2; -1, 1, 12, -5; -1, 2, -5, 18]
  symm := by decide
  even := by decide
  H := !![32, -1, 4, 3; -1, 6, -1, -1; 4, -1, 6, 2; 3, -1, 2, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 0, -1/2, -1/2; 0, 1, 1/10, 1/5; 0, 0, 1, -1/2; 0, 0, 0, 1]
  D := ![2, 10, 57/5, 57/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![14, 6, 6, 5]
  counts := [1, 2, 0, 0, 2, 2, 8, 0, 4, 12, 8, 6, 20, 4, 12, 8, 10, 2, 24, 0, 8, 24, 12, 8, 34, 14, 16, 28, 16, 12, 38, 8, 28, 20, 16, 22, 54, 12, 2, 42, 32, 8, 50, 12, 24, 56, 28, 14, 64, 22, 28, 48, 36, 28, 80, 28, 40, 0, 36, 8, 116, 20, 40, 62, 34, 12, 86, 24, 48, 60, 32, 24, 124, 16, 32, 60, 0, 26, 104, 40, 76, 70, 44, 48, 132, 36, 44, 56, 60, 36, 152, 32, 52, 90, 60, 6, 146, 36, 36, 108, 70, 36, 122, 48, 64, 112, 44, 28, 180, 28, 76, 82, 88, 44, 6, 52, 56, 108, 64, 54, 212, 34, 60, 110, 72, 54, 204, 40, 84, 104, 88, 38, 208, 4, 56, 164, 96, 46, 164, 32, 132, 128, 80, 52, 266, 72, 92, 136, 92, 58, 222, 40, 6, 140, 104, 60, 204, 52, 64, 90, 112, 76, 240, 64, 104, 148, 76, 60, 280, 70, 108, 10, 104, 44, 212, 68, 132, 154, 92, 36, 332, 60, 128, 148, 116, 88]
  hB := by decide
  hcounts := by decide +kernel

def g1 : CountedLevelGram 57 185 where
  G := !![4, -2, -1, 1; -2, 6, 1, 2; -1, 1, 6, 0; 1, 2, 0, 30]
  symm := by decide
  even := by decide
  H := !![18, 6, 2, -1; 6, 12, -1, -1; 2, -1, 10, 0; -1, -1, 0, 2]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, -1/2, -1/4, 1/4; 0, 1, 1/10, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
  D := ![4, 5, 57/10, 57/2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![10, 8, 8, 3]
  counts := [1, 0, 2, 6, 2, 2, 6, 6, 4, 4, 2, 2, 12, 6, 2, 20, 10, 6, 26, 0, 20, 14, 14, 12, 34, 6, 20, 28, 24, 8, 44, 18, 20, 36, 14, 10, 66, 10, 0, 24, 32, 14, 60, 14, 28, 38, 20, 26, 80, 10, 36, 32, 24, 6, 78, 22, 40, 4, 32, 22, 80, 22, 28, 74, 50, 30, 84, 20, 44, 56, 62, 30, 124, 34, 32, 84, 4, 34, 100, 16, 52, 92, 44, 24, 132, 42, 42, 84, 60, 30, 146, 38, 60, 64, 42, 0, 154, 38, 72, 86, 70, 28, 124, 36, 64, 112, 64, 40, 184, 40, 70, 92, 72, 36, 8, 40, 72, 134, 48, 46, 212, 46, 58, 80, 76, 54, 194, 40, 84, 98, 76, 46, 180, 0, 72, 158, 96, 58, 172, 58, 96, 104, 56, 62, 242, 48, 70, 124, 96, 58, 214, 50, 6, 162, 94, 54, 248, 56, 96, 160, 136, 56, 242, 44, 92, 190, 100, 68, 280, 76, 114, 4, 104, 56, 216, 92, 124, 116, 80, 72, 380, 72, 108, 142, 116, 82]
  hB := by decide
  hcounts := by decide +kernel

def g2 : CountedLevelGram 57 185 where
  G := !![4, 1, 2, -1; 1, 6, -2, 2; 2, -2, 12, 1; -1, 2, 1, 16]
  symm := by decide
  even := by decide
  H := !![18, -5, -4, 2; -5, 12, 3, -2; -4, 3, 6, -1; 2, -2, -1, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 1/4, 1/2, -1/4; 0, 1, -10/23, 9/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
  D := ![4, 23/4, 228/23, 57/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![10, 8, 6, 5]
  counts := [1, 0, 2, 2, 2, 0, 8, 2, 4, 10, 6, 4, 16, 10, 10, 12, 10, 4, 26, 0, 16, 18, 10, 8, 34, 10, 12, 24, 16, 12, 42, 14, 20, 28, 18, 16, 54, 6, 0, 38, 32, 18, 58, 14, 32, 54, 28, 20, 72, 18, 28, 40, 32, 14, 80, 22, 40, 2, 24, 18, 100, 18, 36, 64, 50, 30, 82, 20, 40, 56, 50, 18, 124, 34, 40, 72, 4, 36, 96, 24, 60, 80, 36, 28, 128, 42, 42, 72, 60, 22, 150, 42, 52, 78, 54, 2, 146, 34, 56, 106, 78, 28, 126, 28, 64, 112, 48, 44, 188, 32, 70, 82, 88, 40, 6, 44, 80, 114, 56, 44, 212, 42, 66, 102, 68, 60, 202, 40, 84, 102, 76, 56, 200, 4, 72, 150, 96, 52, 172, 54, 108, 116, 80, 54, 266, 56, 70, 132, 88, 40, 214, 54, 6, 142, 90, 62, 228, 48, 80, 122, 120, 60, 242, 52, 100, 166, 92, 64, 280, 60, 114, 10, 104, 52, 204, 88, 116, 138, 96, 68, 340, 64, 100, 142, 116, 78]
  hB := by decide
  hcounts := by decide +kernel

def g3 : CountedLevelGram 57 185 where
  G := !![6, -2, 1, 3; -2, 8, -1, -2; 1, -1, 8, -2; 3, -2, -2, 12]
  symm := by decide
  even := by decide
  H := !![12, 2, -2, -3; 2, 8, 1, 1; -2, 1, 8, 2; -3, 1, 2, 6]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, -1/3, 1/6, 1/2; 0, 1, -1/11, -3/22; 0, 0, 1, -1/3; 0, 0, 0, 1]
  D := ![6, 22/3, 171/22, 19/2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![8, 7, 7, 6]
  counts := [1, 0, 0, 2, 4, 2, 6, 4, 6, 10, 6, 2, 18, 2, 6, 14, 8, 10, 24, 0, 16, 20, 14, 8, 36, 8, 16, 24, 20, 4, 42, 10, 22, 26, 18, 18, 56, 18, 2, 30, 28, 14, 54, 16, 28, 56, 20, 14, 70, 24, 34, 46, 28, 14, 78, 20, 40, 2, 36, 26, 100, 24, 28, 66, 40, 34, 86, 28, 40, 56, 46, 26, 126, 20, 36, 70, 2, 30, 100, 24, 56, 80, 48, 20, 132, 36, 46, 64, 60, 30, 150, 30, 60, 74, 42, 0, 148, 26, 58, 104, 72, 36, 126, 32, 76, 114, 60, 40, 190, 52, 74, 94, 80, 32, 8, 52, 68, 106, 64, 50, 208, 48, 58, 98, 76, 46, 198, 44, 86, 104, 92, 42, 196, 2, 64, 152, 84, 42, 164, 48, 112, 110, 64, 66, 264, 52, 78, 138, 92, 46, 220, 54, 4, 148, 102, 74, 224, 48, 80, 122, 132, 68, 240, 44, 88, 164, 76, 60, 280, 60, 102, 10, 100, 76, 216, 80, 124, 146, 84, 64, 340, 56, 124, 148, 124, 70]
  hB := by decide
  hcounts := by decide +kernel

def g4 : CountedLevelGram 57 185 where
  G := !![4, 2, 1, 1; 2, 10, 5, 2; 1, 5, 12, 1; 1, 2, 1, 10]
  symm := by decide
  even := by decide
  H := !![16, -3, 0, -1; -3, 8, -3, -1; 0, -3, 6, 0; -1, -1, 0, 6]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 1/2, 1/4, 1/4; 0, 1, 1/2, 1/6; 0, 0, 1, 0; 0, 0, 0, 1]
  D := ![4, 9, 19/2, 19/2]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![10, 7, 6, 6]
  counts := [1, 0, 2, 0, 0, 6, 6, 4, 6, 10, 4, 6, 22, 0, 4, 6, 16, 6, 26, 2, 12, 18, 12, 8, 36, 12, 12, 28, 24, 16, 46, 8, 14, 22, 20, 6, 52, 16, 0, 42, 28, 12, 62, 16, 24, 60, 20, 14, 62, 8, 34, 50, 40, 24, 78, 32, 40, 0, 24, 24, 108, 20, 24, 66, 40, 28, 82, 16, 44, 52, 64, 32, 126, 24, 44, 66, 2, 34, 92, 24, 64, 68, 40, 24, 120, 24, 44, 56, 60, 40, 148, 48, 60, 78, 36, 2, 148, 40, 78, 108, 64, 40, 130, 40, 76, 126, 64, 20, 182, 24, 68, 86, 72, 40, 8, 44, 68, 104, 56, 46, 208, 52, 64, 114, 88, 46, 196, 48, 86, 106, 80, 30, 212, 0, 80, 162, 84, 42, 172, 44, 100, 110, 64, 44, 272, 72, 56, 158, 80, 70, 212, 48, 4, 144, 88, 52, 216, 72, 96, 106, 140, 52, 242, 72, 108, 146, 92, 28, 280, 56, 108, 12, 104, 48, 208, 92, 132, 154, 88, 60, 336, 64, 96, 146, 124, 72]
  hB := by decide
  hcounts := by decide +kernel

def g5 : CountedLevelGram 57 185 where
  G := !![6, 0, -3, 3; 0, 6, 1, 2; -3, 1, 8, 2; 3, 2, 2, 18]
  symm := by decide
  even := by decide
  H := !![14, 0, 6, -3; 0, 10, -1, -1; 6, -1, 10, -2; -3, -1, -2, 4]
  mul := by decide
  evenH := by decide
  det := by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl
  U := !![1, 0, -1/2, 1/2; 0, 1, 1/6, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
  D := ![6, 6, 19/3, 57/4]
  posD := by intro i; fin_cases i <;> norm_num
  ldl := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_succ, Matrix.diagonal] <;> norm_num
  triU := by
    intro i j h
    fin_cases i <;> fin_cases j <;> first | rfl | exact absurd h (by decide)
  diagU := by intro i; fin_cases i <;> rfl
  B := ![9, 8, 8, 5]
  counts := [1, 0, 0, 4, 4, 0, 8, 0, 6, 4, 10, 4, 10, 6, 14, 24, 8, 8, 24, 0, 12, 18, 10, 4, 36, 12, 8, 26, 12, 8, 40, 6, 22, 36, 22, 24, 68, 14, 2, 20, 28, 18, 52, 16, 32, 36, 28, 8, 86, 32, 26, 36, 36, 22, 80, 20, 40, 6, 28, 22, 84, 20, 36, 68, 40, 34, 84, 28, 36, 56, 34, 14, 126, 20, 44, 82, 2, 32, 96, 32, 64, 92, 40, 24, 140, 36, 46, 88, 60, 22, 154, 34, 52, 64, 54, 2, 140, 22, 42, 88, 80, 36, 128, 24, 76, 96, 44, 44, 182, 44, 74, 96, 96, 36, 6, 56, 76, 134, 72, 48, 208, 44, 66, 84, 68, 52, 206, 44, 86, 102, 92, 52, 180, 6, 64, 162, 84, 36, 164, 44, 124, 104, 88, 58, 240, 60, 78, 110, 84, 28, 220, 58, 4, 164, 98, 82, 252, 40, 64, 156, 116, 72, 240, 52, 96, 194, 68, 56, 280, 44, 102, 4, 100, 72, 204, 76, 116, 132, 100, 60, 372, 48, 116, 142, 124, 66]
  hB := by decide
  hcounts := by decide +kernel

def grams : Fin 6 → CountedLevelGram 57 185 := ![g0, g1, g2, g3, g4, g5]

def isos : (j : Fin 5) → IsoCert (grams 0).G (grams j.succ).G 57
  | ⟨0, _⟩ => Paper60.OpusBases.X57.iso1
  | ⟨1, _⟩ => Paper60.OpusBases.X57.iso2
  | ⟨2, _⟩ => Paper60.OpusBases.X57.iso3
  | ⟨3, _⟩ => Paper60.OpusBases.X57.iso4
  | ⟨4, _⟩ => Paper60.OpusBases.X57.iso5

end Paper60.SFScan.RE57
