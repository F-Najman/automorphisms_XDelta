import CheckEightInertBase

/-! # The common inert prime 2 at level 193

The lattice data at level 193 come from the Brandt module at 193.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight193

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 193) := ⟨by decide⟩

private def g0 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, -1, 0; 1, 6, 1, -2; -1, 1, 36, 17; 0, -2, 17, 106]
    !![108, -19, 4, -1; -19, 36, -2, 1; 4, -2, 6, -1; -1, 1, -1, 2]
    !![1, 1/2, -1/2, 0; 0, 1, 3/11, -4/11; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 11/2, 386/11, 193/2] ![8, 4, 2, 1]
    [1, 2, 0, 4, 2, 4, 0, 0, 0, 6, 0, 2, 4, 0, 0, 8, 2, 0, 4, 2, 12, 0, 2, 12, 4, 6, 8, 8, 8, 0, 4, 8, 8, 4, 4, 4, 6, 4, 18, 4, 0, 0, 4, 0, 10, 12, 4, 14, 12, 2, 0, 4, 4, 8, 20, 8, 20, 8, 16, 4, 32, 8, 16, 8, 18, 0, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 1, -1; 2, 12, 2, 3; 1, 2, 18, 9; -1, 3, 9, 54]
    !![54, -9, -3, 2; -9, 18, -1, -1; -3, -1, 12, -2; 2, -1, -2, 4]
    !![1, 1/2, 1/4, -1/4; 0, 1, 3/22, 7/22; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 11, 193/11, 193/4] ![6, 3, 2, 1]
    [1, 0, 2, 0, 0, 0, 4, 0, 2, 2, 6, 0, 2, 2, 2, 2, 4, 2, 6, 6, 0, 0, 4, 2, 6, 0, 2, 6, 6, 4, 16, 8, 8, 2, 8, 4, 10, 10, 8, 8, 14, 2, 10, 4, 10, 12, 18, 6, 12, 12, 18, 8, 18, 10, 14, 8, 18, 20, 6, 10, 12, 2, 16, 10, 20, 16, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![8, 3, 4, -3; 3, 10, 0, -5; 4, 0, 24, -9; -3, -5, -9, 30]
    !![30, -9, -5, 0; -9, 24, 3, 4; -5, 3, 10, 3; 0, 4, 3, 8]
    !![1, 3/8, 1/2, -3/8; 0, 1, -12/71, -31/71; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![8, 71/8, 1544/71, 193/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 6, 0, 2, 6, 4, 4, 8, 6, 8, 2, 4, 4, 2, 8, 8, 2, 8, 2, 6, 6, 12, 2, 4, 6, 14, 2, 8, 2, 8, 2, 10, 10, 12, 12, 8, 12, 16, 8, 4, 12, 10, 8, 20, 8, 16, 18, 14, 2, 26, 2, 14, 10, 12, 6, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, -1, 3; -3, 14, -3, -4; -1, -3, 16, 6; 3, -4, 6, 28]
    !![28, 6, 4, -3; 6, 16, 3, 1; 4, 3, 14, -3; -3, 1, -3, 8]
    !![1, -3/8, -1/8, 3/8; 0, 1, -27/103, -23/103; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 103/8, 1544/103, 193/8] ![4, 3, 3, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 4, 0, 0, 2, 4, 2, 4, 2, 6, 4, 2, 0, 6, 8, 4, 2, 10, 4, 6, 4, 6, 4, 6, 2, 8, 10, 10, 8, 10, 0, 6, 8, 12, 12, 16, 6, 8, 8, 6, 2, 18, 4, 8, 10, 10, 6, 14, 10, 10, 2, 12, 10, 24, 14, 12, 18, 12, 10, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, -2, 1; 2, 12, -5, 4; -2, -5, 20, 7; 1, 4, 7, 54]
    !![54, -7, 4, -1; -7, 20, 5, -2; 4, 5, 12, -2; -1, -2, -2, 4]
    !![1, 1/2, -1/2, 1/4; 0, 1, -4/11, 7/22; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 11, 193/11, 193/4] ![6, 3, 2, 1]
    [1, 0, 2, 0, 0, 0, 4, 0, 2, 0, 8, 2, 0, 4, 4, 0, 0, 0, 6, 6, 0, 4, 6, 0, 8, 0, 0, 8, 8, 8, 16, 0, 6, 4, 4, 4, 12, 12, 2, 8, 16, 0, 12, 8, 14, 8, 16, 6, 16, 8, 26, 12, 20, 4, 12, 12, 16, 16, 0, 12, 8, 4, 12, 8, 24, 20, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![8, 2, 4, 3; 2, 10, -3, -3; 4, -3, 24, -2; 3, -3, -2, 28]
    !![32, -10, -7, -5; -10, 24, 5, 4; -7, 5, 10, 2; -5, 4, 2, 8]
    !![1, 1/4, 1/2, 3/8; 0, 1, -8/19, -15/38; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![8, 19/2, 386/19, 193/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 2, 2, 0, 2, 0, 0, 0, 2, 6, 0, 4, 4, 4, 2, 4, 0, 10, 6, 8, 2, 6, 10, 10, 2, 8, 0, 2, 2, 8, 6, 4, 8, 14, 2, 8, 4, 8, 8, 14, 10, 12, 8, 4, 10, 18, 6, 4, 14, 8, 2, 20, 12, 12, 8, 18, 6, 28, 14, 4, 14, 10, 6, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![12, 4, 2, 5; 4, 14, 3, 3; 2, 3, 16, -4; 5, 3, -4, 20]
    !![20, -4, -3, -5; -4, 16, -3, -2; -3, -3, 14, 4; -5, -2, 4, 12]
    !![1, 1/3, 1/6, 5/12; 0, 1, 7/38, 2/19; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![12, 38/3, 579/38, 193/12] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 0, 2, 2, 2, 2, 2, 2, 4, 2, 4, 2, 4, 4, 6, 2, 4, 4, 4, 2, 8, 2, 4, 4, 6, 6, 10, 4, 8, 6, 8, 6, 12, 4, 4, 8, 14, 6, 14, 6, 10, 10, 8, 6, 14, 10, 14, 8, 14, 8, 12, 8, 14, 8, 12, 6, 20, 4, 12, 16, 16, 12, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, 3, -2; -1, 12, -2, 6; 3, -2, 18, 1; -2, 6, 1, 36]
    !![36, 1, -6, 2; 1, 18, 2, -3; -6, 2, 12, -1; 2, -3, -1, 6]
    !![1, -1/6, 1/2, -1/3; 0, 1, -9/71, 34/71; 0, 0, 1, 1/6; 0, 0, 0, 1]
    ![6, 71/6, 1158/71, 193/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 2, 4, 2, 0, 2, 2, 2, 4, 4, 2, 6, 2, 4, 4, 2, 4, 8, 2, 4, 6, 8, 6, 12, 6, 8, 8, 10, 4, 12, 6, 10, 8, 12, 4, 10, 2, 10, 12, 10, 2, 14, 8, 12, 6, 12, 8, 12, 4, 18, 10, 14, 6, 20, 4, 16, 10, 20, 10, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![14, 6, 1, -7; 6, 16, 5, -4; 1, 5, 16, -7; -7, -4, -7, 20]
    !![20, -7, 4, 7; -7, 16, -5, -1; 4, -5, 16, 6; 7, -1, 6, 14]
    !![1, 3/7, 1/14, -1/2; 0, 1, 16/47, -7/94; 0, 0, 1, -3/7; 0, 0, 0, 1]
    ![14, 94/7, 1351/94, 193/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 2, 4, 2, 4, 4, 2, 4, 4, 0, 4, 0, 2, 0, 4, 6, 6, 2, 14, 2, 4, 8, 6, 4, 10, 0, 4, 10, 6, 8, 10, 6, 6, 12, 14, 8, 14, 2, 10, 6, 8, 0, 18, 4, 20, 6, 14, 6, 12, 12, 14, 2, 6, 12, 18, 16, 8, 18, 16, 14, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 0, 1; 0, 22, 9, 3; 0, 9, 30, 10; 1, 3, 10, 36]
    !![98, 0, 1, -3; 0, 10, -3, 0; 1, -3, 8, -2; -3, 0, -2, 6]
    !![1, 0, 0, 1/2; 0, 1, 9/22, 3/22; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![2, 22, 579/22, 193/6] ![8, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 4, 0, 0, 6, 6, 2, 8, 4, 8, 4, 0, 4, 8, 6, 8, 4, 8, 4, 8, 4, 8, 4, 8, 6, 10, 0, 12, 4, 12, 2, 16, 8, 14, 12, 8, 4, 16, 6, 4, 8, 8, 14, 12, 8, 12, 12, 12, 0, 30, 8, 16, 8, 14, 8, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![4, -2, -1, -2; -2, 18, -3, -3; -1, -3, 18, 7; -2, -3, 7, 36]
    !![54, 7, 3, 3; 7, 12, 2, 1; 3, 2, 12, -2; 3, 1, -2, 6]
    !![1, -1/2, -1/4, -1/2; 0, 1, -7/34, -4/17; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![4, 17, 579/34, 193/6] ![6, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 0, 2, 6, 2, 0, 2, 4, 2, 4, 0, 2, 6, 2, 4, 8, 8, 2, 10, 0, 2, 2, 2, 6, 16, 4, 8, 6, 8, 8, 14, 8, 6, 10, 12, 2, 18, 4, 8, 6, 6, 0, 20, 12, 14, 6, 12, 10, 10, 12, 22, 6, 16, 10, 14, 4, 8, 2, 20, 8, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, -1, -1; 2, 16, 5, 0; -1, 5, 28, -6; -1, 0, -6, 26]
    !![54, -8, 4, 3; -8, 14, -3, -1; 4, -3, 8, 2; 3, -1, 2, 8]
    !![1, 1/2, -1/4, -1/4; 0, 1, 11/30, 1/30; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![4, 15, 386/15, 193/8] ![6, 3, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, 4, 2, 4, 2, 4, 4, 2, 4, 8, 8, 6, 4, 8, 4, 4, 4, 4, 2, 10, 4, 10, 10, 6, 8, 12, 4, 4, 6, 8, 8, 12, 8, 4, 8, 4, 2, 20, 4, 10, 8, 16, 6, 16, 12, 16, 8, 12, 8, 20, 14, 12, 16, 12, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![12, 1, 4, 3; 1, 14, -3, -3; 4, -3, 16, -4; 3, -3, -4, 20]
    !![20, -4, -7, -5; -4, 16, 5, 4; -7, 5, 16, 5; -5, 4, 5, 12]
    !![1, 1/12, 1/3, 1/4; 0, 1, -40/167, -39/167; 0, 0, 1, -5/12; 0, 0, 0, 1]
    ![12, 167/12, 2316/167, 193/12] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 0, 2, 2, 2, 0, 4, 0, 4, 8, 6, 2, 2, 0, 4, 2, 2, 2, 2, 4, 10, 0, 4, 12, 6, 12, 12, 0, 10, 10, 2, 4, 10, 4, 2, 6, 18, 2, 10, 2, 14, 8, 12, 2, 14, 4, 22, 12, 12, 10, 16, 18, 14, 8, 4, 8, 12, 6, 12, 18, 22, 4, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g13 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![12, -3, -2, -5; -3, 14, 5, 7; -2, 5, 14, 4; -5, 7, 4, 24]
    !![18, 2, 1, 3; 2, 18, -5, -4; 1, -5, 16, -1; 3, -4, -1, 10]
    !![1, -1/4, -1/6, -5/12; 0, 1, 18/53, 23/53; 0, 0, 1, 1/10; 0, 0, 0, 1]
    ![12, 53/4, 1930/159, 193/10] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 0, 2, 4, 0, 2, 2, 2, 4, 2, 2, 4, 6, 0, 4, 2, 8, 0, 2, 4, 10, 6, 10, 6, 8, 0, 6, 4, 8, 8, 6, 6, 10, 4, 10, 4, 12, 4, 8, 2, 14, 14, 10, 6, 12, 4, 12, 10, 8, 14, 18, 10, 12, 10, 16, 4, 24, 10, 10, 18, 16, 10, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g14 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![8, 3, -2, -4; 3, 10, -4, 2; -2, -4, 18, -3; -4, 2, -3, 36]
    !![30, -9, 2, 4; -9, 24, 4, -2; 2, 4, 12, 1; 4, -2, 1, 6]
    !![1, 3/8, -1/4, -1/2; 0, 1, -26/71, 28/71; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![8, 71/8, 1158/71, 193/6] ![4, 4, 2, 2]
    [1, 0, 0, 0, 2, 2, 2, 0, 0, 2, 2, 2, 2, 2, 0, 6, 2, 2, 10, 0, 2, 8, 2, 2, 8, 2, 6, 6, 12, 10, 8, 2, 6, 4, 8, 2, 12, 6, 10, 8, 14, 2, 14, 6, 20, 6, 8, 6, 16, 10, 12, 10, 6, 6, 8, 6, 12, 12, 10, 8, 24, 2, 14, 4, 22, 6, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g15 : CountedGram 193 66 :=
  checkedPrimeGram <| checkedGram
    !![8, 1, 2, -3; 1, 14, -1, 0; 2, -1, 18, -6; -3, 0, -6, 22]
    !![26, -2, -2, 3; -2, 14, 1, 0; -2, 1, 12, 3; 3, 0, 3, 10]
    !![1, 1/8, 1/4, -3/8; 0, 1, -10/111, 1/37; 0, 0, 1, -3/10; 0, 0, 0, 1]
    ![8, 111/8, 1930/111, 193/10] ![4, 3, 2, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 0, 2, 2, 4, 4, 0, 2, 4, 4, 4, 8, 2, 6, 6, 6, 0, 8, 6, 6, 0, 6, 2, 6, 2, 6, 2, 8, 10, 12, 2, 8, 8, 12, 6, 20, 10, 12, 8, 6, 8, 18, 10, 8, 8, 10, 8, 10, 8, 14, 8, 14, 8, 26, 6, 8, 8, 14, 14, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 16 → CountedGram 193 66 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]

private noncomputable def family (i : Fin 15) : SH (Gamma0 193) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 15) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 15) (n : ℕ) (hn : n ≤ 66) :
    coeffLin 193 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-2, -1, -1, -2, -2, -2, -2, -2, -1, -2, 0, -2, -2, -2, -3; 1, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1; 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, 0, -1, -1, 0; -1, -1, -1, -1, 0, -1, -1, -1, -1, -1, -1, -1, -1, -1, 0; 0, 0, 0, 2, 0, 1, 0, 1, 0, 0, 0, 2, 1, 1, 0; 0, 0, 0, 0, 1, 1, 1, 0, 0, 0, -2, 0, 1, 1, 2; 0, 1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 1, 1, 1, 0; 0, 1, 0, 0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -2, 0, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, -1, -1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, -1, 0, 0, -1]

private theorem sturm : (Gamma0 193).index ≤ 6 * 33 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 15, ∀ n : Fin (33 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 15, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 193 2 (family i) = ∑ j : Fin 15,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace193 : StrictTraceDelta 193 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 15 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  let leftInverse : Fin 1 → Fin 15 → Fin 15 → ℤ :=
    ![![![80, -96, -130, 2, 20, -32, 66, 104, 26, 112, -60, -72, -92, 130, 168], ![-152, 160, 230, 18, -28, 56, -118, -176, -38, -176, 84, 168, 164, -270, -328], ![-32, 48, 65, 39, -10, 24, -17, -44, -5, -56, 14, 36, 46, -73, -100], ![-64, 96, 120, 8, -16, 32, -56, -96, -24, -96, 48, 64, 80, -120, -160], ![80, -96, -128, -16, 32, -48, 64, 80, 16, 96, -64, -96, -96, 144, 160], ![56, -48, -87, -9, 6, 16, 23, 60, 27, 40, -2, -44, -50, 103, 108], ![0, -32, -6, -10, -4, -16, 6, 8, -2, 16, -20, -24, -20, 22, 24], ![-48, 32, 70, -6, 4, 0, -38, -56, -14, -48, 20, 56, 52, -102, -120], ![32, -16, -19, -5, -2, -8, 3, 4, -1, 8, -10, -12, -10, 11, 12], ![-48, 64, 68, 12, -8, 16, -36, -64, -4, -64, 24, 48, 56, -84, -112], ![32, -32, -58, -22, 4, -16, 26, 56, 2, 48, -12, -40, -44, 74, 104], ![40, -48, -61, -3, 2, -16, 29, 52, 9, 56, -22, -36, -38, 77, 100], ![-48, 64, 84, -4, -8, 16, -20, -64, -20, -64, 24, 48, 56, -100, -112], ![72, -96, -140, -12, 24, -24, 60, 104, 20, 96, -40, -96, -88, 148, 192], ![0, -16, -27, 3, -18, -8, 11, 36, 7, 40, 6, -12, -26, 51, 76]]]
  exact fixedTrace_of_degeneracy_scaled (N := 193) (M := 193) (p := 2) (B := 66)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 64)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace193

end Paper60.SectionSeven.Brandt.Eight193
