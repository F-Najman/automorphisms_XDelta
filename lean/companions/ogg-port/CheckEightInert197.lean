import CheckEightInertBase

/-! # The common inert prime 2 at level 197

The lattice data at level 197 come from the Brandt module at 197.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight197

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 197) := ⟨by decide⟩

private def g0 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 50, 1; -1, -2, 1, 100]
    !![100, 1, 2, 1; 1, 50, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 197/4, 197/2] ![8, 5, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 4, 4, 0, 0, 0, 2, 4, 6, 4, 0, 0, 4, 0, 4, 6, 4, 12, 8, 0, 4, 8, 6, 12, 8, 4, 6, 12, 8, 0, 8, 8, 4, 8, 4, 4, 12, 4, 12, 2, 10, 12, 16, 4, 16, 12, 20, 8, 8, 8, 12, 8, 16, 4, 10, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 8, 3, 2; 1, 3, 26, 1; 1, 2, 1, 50]
    !![50, 1, -2, -1; 1, 26, -3, -1; -2, -3, 8, 0; -1, -1, 0, 4]
    !![1, 0, 1/4, 1/4; 0, 1, 3/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 197/8, 197/4] ![5, 4, 2, 1]
    [1, 0, 2, 0, 2, 0, 4, 0, 2, 0, 0, 0, 4, 2, 4, 2, 4, 2, 6, 2, 4, 2, 4, 6, 8, 2, 6, 2, 6, 4, 4, 4, 4, 4, 8, 8, 8, 8, 14, 8, 8, 10, 14, 8, 10, 12, 8, 2, 18, 6, 20, 10, 12, 6, 12, 14, 14, 8, 12, 12, 18, 8, 12, 12, 12, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 0, 3; -3, 14, 3, 0; 0, 3, 16, 6; 3, 0, 6, 28]
    !![28, 6, 0, -3; 6, 16, -3, 0; 0, -3, 14, -3; -3, 0, -3, 8]
    !![1, -3/8, 0, 3/8; 0, 1, 24/103, 9/103; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 103/8, 1576/103, 197/8] ![4, 3, 3, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 4, 0, 0, 0, 6, 2, 4, 2, 4, 4, 2, 6, 2, 6, 2, 2, 12, 8, 6, 0, 8, 4, 6, 2, 6, 2, 10, 6, 16, 6, 10, 10, 10, 4, 12, 6, 8, 12, 8, 2, 14, 4, 12, 10, 12, 0, 8, 8, 14, 18, 10, 12, 16, 10, 10, 18, 10, 8, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 0, 3; -1, 14, -5, -1; 0, -5, 16, 2; 3, -1, 2, 26]
    !![26, 2, 1, -3; 2, 16, 5, 0; 1, 5, 14, -1; -3, 0, -1, 8]
    !![1, -1/8, 0, 3/8; 0, 1, -40/111, -5/111; 0, 0, 1, 1/8; 0, 0, 0, 1]
    ![8, 111/8, 1576/111, 197/8] ![4, 3, 3, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 2, 0, 4, 0, 6, 4, 2, 2, 2, 0, 0, 4, 6, 8, 4, 6, 10, 6, 6, 0, 6, 8, 12, 2, 8, 2, 6, 2, 14, 0, 6, 12, 8, 4, 12, 6, 14, 10, 14, 8, 12, 10, 10, 6, 10, 6, 6, 4, 12, 16, 12, 6, 20, 4, 10, 22, 14, 10, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![12, 3, 3, 1; 3, 14, 3, 3; 3, 3, 16, -3; 1, 3, -3, 18]
    !![18, -3, -3, -1; -3, 16, -3, -3; -3, -3, 14, 3; -1, -3, 3, 12]
    !![1, 1/4, 1/4, 1/12; 0, 1, 9/53, 11/53; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![12, 53/4, 788/53, 197/12] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 2, 2, 4, 2, 6, 4, 8, 2, 4, 4, 2, 0, 6, 2, 4, 6, 8, 2, 10, 4, 8, 8, 6, 8, 10, 8, 8, 6, 12, 6, 12, 4, 10, 8, 4, 4, 18, 8, 12, 12, 12, 8, 20, 10, 14, 6, 8, 6, 18, 10, 12, 10, 18, 10, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![10, 1, -1, -1; 1, 14, -5, -1; -1, -5, 16, -1; -1, -1, -1, 20]
    !![20, -1, 1, 1; -1, 16, 5, 1; 1, 5, 14, 1; 1, 1, 1, 10]
    !![1, 1/10, -1/10, -1/10; 0, 1, -49/139, -9/139; 0, 0, 1, -1/10; 0, 0, 0, 1]
    ![10, 139/10, 1970/139, 197/10] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 2, 0, 2, 2, 0, 4, 2, 2, 2, 4, 4, 4, 2, 4, 2, 6, 6, 4, 2, 8, 4, 6, 2, 6, 4, 12, 2, 8, 6, 4, 6, 14, 0, 6, 10, 14, 2, 12, 4, 12, 8, 10, 8, 16, 10, 8, 8, 10, 6, 16, 10, 14, 10, 12, 6, 22, 8, 12, 16, 16, 10, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![10, 3, 0, -5; 3, 12, -5, 0; 0, -5, 20, -6; -5, 0, -6, 24]
    !![24, -6, 0, 5; -6, 20, 5, 0; 0, 5, 12, 3; 5, 0, 3, 10]
    !![1, 3/10, 0, -1/2; 0, 1, -50/111, 5/37; 0, 0, 1, -3/10; 0, 0, 0, 1]
    ![10, 111/10, 1970/111, 197/10] ![4, 3, 2, 2]
    [1, 0, 0, 0, 0, 2, 2, 0, 2, 0, 2, 2, 4, 2, 2, 6, 4, 2, 4, 2, 6, 4, 6, 6, 8, 4, 6, 2, 4, 4, 8, 4, 6, 4, 6, 6, 12, 2, 6, 6, 12, 4, 16, 8, 10, 10, 12, 6, 16, 4, 14, 8, 12, 4, 12, 12, 14, 10, 16, 6, 24, 8, 10, 14, 18, 10, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![10, -1, 1, 0; -1, 10, 0, -1; 1, 0, 20, -2; 0, -1, -2, 20]
    !![20, 2, -1, 0; 2, 20, 0, 1; -1, 0, 10, 1; 0, 1, 1, 10]
    !![1, -1/10, 1/10, 0; 0, 1, 1/99, -10/99; 0, 0, 1, -1/10; 0, 0, 0, 1]
    ![10, 99/10, 1970/99, 197/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 2, 4, 2, 0, 0, 4, 8, 4, 0, 6, 0, 12, 0, 10, 4, 4, 0, 4, 10, 8, 2, 8, 6, 8, 6, 4, 8, 10, 0, 4, 4, 16, 0, 12, 4, 10, 12, 4, 12, 16, 8, 8, 4, 12, 12, 22, 8, 16, 4, 14, 8, 32, 8, 10, 8, 20, 12, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 3, 1; 0, 12, -1, -6; 3, -1, 18, 1; 1, -6, 1, 36]
    !![36, -1, -6, -1; -1, 18, 1, 3; -6, 1, 12, 0; -1, 3, 0, 6]
    !![1, 0, 1/2, 1/6; 0, 1, -1/12, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 197/12, 197/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 0, 8, 0, 0, 2, 0, 4, 4, 4, 0, 8, 0, 8, 0, 8, 0, 2, 0, 4, 18, 8, 0, 4, 8, 16, 6, 12, 8, 8, 10, 4, 0, 12, 10, 12, 4, 8, 16, 0, 4, 14, 8, 8, 4, 12, 14, 22, 0, 16, 4, 8, 4, 28, 10, 12, 0, 20, 12, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -3, -1; 0, 12, -5, 6; -3, -5, 20, -2; -1, 6, -2, 36]
    !![36, 2, 6, 1; 2, 20, 5, -3; 6, 5, 12, 0; 1, -3, 0, 6]
    !![1, 0, -1/2, -1/6; 0, 1, -5/12, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 197/12, 197/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 0, 4, 4, 4, 2, 0, 0, 0, 4, 4, 8, 0, 4, 4, 4, 0, 6, 4, 4, 10, 8, 4, 16, 4, 12, 14, 4, 4, 8, 6, 4, 4, 12, 6, 8, 0, 12, 4, 12, 8, 14, 8, 8, 12, 16, 10, 22, 8, 16, 8, 8, 4, 20, 2, 16, 8, 20, 12, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![18, -9, 8, -8; -9, 18, 1, 9; 8, 1, 20, -9; -8, 9, -9, 20]
    !![20, 11, -9, -1; 11, 22, -10, -10; -9, -10, 18, 9; -1, -10, 9, 18]
    !![1, -1/2, 4/9, -4/9; 0, 1, 10/27, 10/27; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![18, 27/2, 394/27, 197/18] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 6, 12, 6, 0, 0, 0, 0, 0, 0, 6, 0, 12, 0, 6, 0, 0, 0, 0, 18, 12, 6, 24, 6, 12, 18, 0, 0, 6, 0, 0, 0, 12, 0, 0, 0, 18, 0, 12, 24, 12, 12, 0, 12, 12, 24, 30, 0, 24, 0, 6, 0, 24, 0, 18, 12, 24, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, 0; 0, 16, -3, 7; -1, -3, 38, 11; 0, 7, 11, 40]
    !![100, 1, 3, -1; 1, 14, 2, -3; 3, 2, 6, -2; -1, -3, -2, 6]
    !![1, 0, -1/2, 0; 0, 1, -3/16, 7/16; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![2, 16, 591/16, 197/6] ![8, 3, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 0, 0, 4, 0, 0, 0, 2, 4, 0, 4, 2, 10, 4, 0, 12, 10, 8, 0, 8, 4, 16, 4, 10, 8, 4, 2, 22, 4, 6, 12, 8, 4, 12, 0, 12, 8, 16, 8, 12, 6, 8, 8, 12, 0, 12, 0, 16, 20, 8, 4, 16, 4, 8, 8, 6, 4, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, -1; 0, 20, -9, 2; 1, -9, 24, -11; -1, 2, -11, 30]
    !![50, -1, -2, 1; -1, 12, 5, 1; -2, 5, 12, 4; 1, 1, 4, 8]
    !![1, 0, 1/4, -1/4; 0, 1, -9/20, 1/10; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 20, 197/10, 197/8] ![5, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 0, 6, 4, 2, 4, 6, 0, 14, 4, 0, 6, 2, 4, 6, 2, 2, 8, 8, 2, 4, 2, 4, 8, 10, 8, 4, 14, 8, 0, 10, 16, 18, 2, 14, 2, 2, 2, 16, 10, 16, 18, 18, 2, 2, 8, 16, 4, 8, 12, 28, 8, 14, 8, 16, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g13 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![10, 4, 5, -1; 4, 10, 1, -2; 5, 1, 12, -5; -1, -2, -5, 52]
    !![30, -11, -12, -1; -11, 24, 3, 1; -12, 3, 22, 2; -1, 1, 2, 4]
    !![1, 2/5, 1/2, -1/10; 0, 1, -5/42, -4/21; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![10, 42/5, 197/21, 197/4] ![4, 4, 3, 1]
    [1, 0, 0, 0, 0, 4, 6, 0, 2, 0, 2, 0, 2, 0, 6, 0, 6, 4, 0, 2, 6, 0, 4, 2, 8, 0, 8, 4, 8, 2, 4, 6, 8, 10, 4, 6, 10, 6, 14, 12, 10, 6, 8, 8, 10, 18, 10, 2, 16, 2, 14, 6, 6, 4, 32, 16, 16, 4, 16, 10, 16, 4, 12, 18, 14, 6, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g14 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![6, 2, 1, -3; 2, 14, -1, -6; 1, -1, 20, 0; -3, -6, 0, 28]
    !![36, -4, -2, 3; -4, 16, 1, 3; -2, 1, 10, 0; 3, 3, 0, 8]
    !![1, 1/3, 1/6, -1/2; 0, 1, -1/10, -3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 40/3, 197/10, 197/8] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 0, 2, 2, 0, 2, 0, 6, 0, 6, 4, 4, 2, 2, 2, 8, 0, 6, 4, 8, 6, 2, 12, 8, 6, 2, 4, 12, 2, 12, 4, 10, 2, 6, 8, 14, 2, 8, 4, 8, 18, 6, 4, 10, 6, 8, 6, 14, 6, 16, 6, 12, 10, 14, 10, 22, 12, 12, 18, 18, 18, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g15 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![10, -1, 0, -1; -1, 12, 3, -4; 0, 3, 14, -6; -1, -4, -6, 28]
    !![20, 2, 0, 1; 2, 18, -3, 2; 0, -3, 16, 3; 1, 2, 3, 8]
    !![1, -1/10, 0, -1/10; 0, 1, 30/119, -41/119; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![10, 119/10, 1576/119, 197/8] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 2, 2, 2, 0, 0, 4, 0, 6, 0, 4, 2, 6, 0, 2, 4, 8, 2, 4, 4, 6, 2, 2, 14, 10, 6, 4, 4, 12, 10, 8, 0, 6, 8, 6, 8, 12, 6, 6, 2, 12, 16, 6, 4, 10, 4, 10, 6, 14, 4, 22, 2, 16, 6, 14, 8, 22, 4, 12, 18, 18, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g16 : CountedGram 197 66 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, 0; 0, 10, -1, -3; -1, -1, 40, 20; 0, -3, 20, 60]
    !![100, 0, 3, -1; 0, 20, 0, 1; 3, 0, 6, -2; -1, 1, -2, 4]
    !![1, 0, -1/2, 0; 0, 1, -1/10, -3/10; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 10, 197/5, 197/4] ![8, 3, 2, 1]
    [1, 2, 0, 0, 2, 2, 4, 0, 0, 6, 0, 0, 0, 0, 4, 0, 2, 0, 0, 0, 6, 8, 4, 0, 8, 2, 12, 0, 4, 4, 14, 4, 14, 8, 4, 4, 18, 4, 10, 16, 8, 8, 12, 4, 14, 14, 16, 4, 16, 10, 12, 0, 4, 8, 24, 4, 14, 12, 8, 0, 16, 4, 12, 8, 6, 4, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 17 → CountedGram 197 66 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16]

private noncomputable def family (i : Fin 16) : SH (Gamma0 197) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 16) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 16) (n : ℕ) (hn : n ≤ 66) :
    coeffLin 197 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 16) (Fin 16) ℤ :=
  !![-4, -2, -2, -4, -4, -4, -4, -4, -4, -4, 0, -2, -8, -2, -4, -2; 2, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, -5; 2, 0, 0, 0, 2, 2, 0, 0, 0, 0, -2, 0, 5, 0, 0, 3; 0, 2, 0, 0, 2, 0, 0, 4, 0, 0, 0, 0, 1, 4, 0, 1; 0, 0, 2, 2, 0, 0, 4, 0, 0, 0, 2, 2, -3, 0, 2, 5; 0, 0, 2, 0, 0, 2, 0, 0, 4, 0, 2, 0, -1, 0, 0, -1; 0, 0, 0, 0, 2, 0, 0, 0, 0, 6, 0, 0, 1, 0, -1, 0; 0, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 2, -1, -1, 0, 1; 0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 1, 1, 0, -1; 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 1, -1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 2, -2, 0, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 2, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4]

private theorem sturm : (Gamma0 197).index ≤ 6 * 33 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 16, ∀ n : Fin (33 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 16, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 197 2 (family i) = ∑ j : Fin 16,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace197 : StrictTraceDelta 197 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 16 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  let leftInverse : Fin 1 → Fin 16 → Fin 16 → ℤ :=
    ![![![-3184, 3928, -1050, -634, -1592, 1288, 2522, 388, -1072, -308, -2202, -1768, -2550, -2066, 628, -1488], ![-4454, -716, -2779, 1912, 3135, -2954, -2895, -1889, 1626, -2674, 6091, 3522, 1677, 3964, -2173, -384], ![2276, -3212, 3829, 4084, -1543, 1666, 373, 1501, -554, 2982, -3889, -1754, 873, -1898, 1545, 1872], ![6940, -4008, 1743, 4622, -4573, 2366, 195, 2711, -304, 3514, -2105, -2182, -363, -906, 2619, 4860], ![-7636, 8100, -2471, -9678, 4225, -1330, 7079, -767, -92, -4228, -249, -872, -639, -2038, -2347, -6290], ![166, -1808, -2569, -3170, 83, 1078, -795, -741, 2, -1540, 2395, 1884, 655, 394, 459, -2078], ![3064, -2298, 2681, 6511, -1149, 0, -1915, 1149, -383, 2681, -1532, -1532, -766, -383, 1915, 3830], ![-5201, 2058, -602, -2590, 1421, 238, 2023, 105, 1617, -1106, -665, 406, 70, -490, -217, -1757], ![-2403, -1542, 1092, -76, 139, -1554, -1719, -2533, -1321, -1610, 1233, -398, 354, -180, -1557, -153], ![-160, 386, -1400, -207, -80, -70, -978, 262, 741, 483, 1277, 962, 47, 1203, -184, -452], ![1762, 642, 672, -636, -1800, 1106, 2124, 3214, -754, 1484, -4780, -2484, -2964, -3764, 1222, 554], ![1808, 464, -266, -610, 904, -1890, -3426, -1352, 474, -364, 1924, 1462, 2418, 2224, -1138, 818], ![548, -1188, 2114, 776, 274, 910, -1074, 2722, -58, 1764, -2430, -1016, -228, -702, 94, 1280], ![4852, -2456, 2240, 178, -2936, 112, -2112, 500, -1492, 1372, -1124, -620, -688, 986, 754, 570], ![-1978, 2292, -2562, -1118, 1692, 140, 2722, -2056, 816, -966, 1276, 1906, -860, -108, -398, -628], ![2224, -1612, -1988, -608, 1112, -1708, -3028, -4178, 156, -2156, 4502, 2178, 2832, 3922, -1732, -1224]]]
  exact fixedTrace_of_degeneracy_scaled (N := 197) (M := 197) (p := 2) (B := 66)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 10724)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace197

end Paper60.SectionSeven.Brandt.Eight197
