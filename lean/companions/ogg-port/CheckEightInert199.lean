import CheckEightInertBase

/-! # The common inert prime 3 at level 199

The lattice data at level 199 come from the Brandt module at 199.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight199

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 199) := ⟨by decide⟩

private def g0 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 100, 0; 0, 1, 0, 100]
    !![100, 0, -1, 0; 0, 100, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 199/2, 199/2] ![10, 10, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0, 4, 0, 8, 0, 4, 8, 0, 0, 8, 8, 0, 0, 0, 8, 0, 0, 0, 4, 20, 16, 16, 24, 16, 0, 24, 16, 8, 16, 16, 24, 8, 16, 4, 32, 32, 0, 24, 0, 8, 32, 20, 8, 24, 16, 0, 16, 16, 16, 16, 36, 8, 0, 16, 16, 32, 16, 16, 24, 8, 0, 24, 16, 0, 16, 32, 8, 20, 16, 28, 40, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, -1, 0; 0, 4, 0, -1; -1, 0, 50, 0; 0, -1, 0, 50]
    !![50, 0, 1, 0; 0, 50, 0, 1; 1, 0, 4, 0; 0, 1, 0, 4]
    !![1, 0, -1/4, 0; 0, 1, 0, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 199/4, 199/4] ![7, 7, 2, 2]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 4, 0, 4, 0, 8, 0, 0, 0, 0, 4, 12, 8, 12, 0, 8, 4, 4, 16, 16, 4, 12, 8, 0, 8, 12, 0, 8, 16, 8, 0, 12, 0, 16, 8, 16, 8, 12, 20, 16, 8, 12, 16, 24, 8, 16, 20, 4, 24, 12, 8, 16, 8, 16, 8, 8, 24, 28, 0, 16, 16, 8, 8, 32, 16, 16, 24, 16, 0, 8, 16, 16, 8, 24, 8, 16, 4, 12, 24, 0, 8, 24, 8, 28, 16, 28, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 0; 0, 8, 0, 3; 3, 0, 26, 0; 0, 3, 0, 26]
    !![26, 0, -3, 0; 0, 26, 0, -3; -3, 0, 8, 0; 0, -3, 0, 8]
    !![1, 0, 3/8, 0; 0, 1, 0, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 199/8, 199/8] ![5, 5, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 4, 4, 0, 4, 8, 8, 0, 12, 0, 0, 4, 8, 0, 4, 16, 4, 8, 8, 0, 4, 8, 8, 4, 20, 8, 0, 16, 16, 0, 0, 8, 8, 0, 4, 0, 8, 16, 12, 8, 12, 8, 16, 8, 28, 0, 12, 8, 16, 0, 12, 16, 12, 12, 24, 0, 16, 16, 24, 16, 28, 8, 16, 24, 24, 8, 32, 16, 16, 16, 8, 8, 24, 24, 16, 16, 16, 4, 16, 8, 20, 32, 16, 0, 24, 8, 20, 8, 32, 8, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 4; 0, 8, 4, 3; 3, 4, 28, 3; 4, 3, 3, 28]
    !![28, 3, -3, -4; 3, 28, -4, -3; -3, -4, 8, 0; -4, -3, 0, 8]
    !![1, 0, 3/8, 1/2; 0, 1, 1/2, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 199/8, 199/8] ![5, 5, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 8, 8, 4, 0, 0, 0, 8, 8, 8, 8, 8, 4, 0, 0, 8, 8, 8, 4, 12, 8, 0, 4, 12, 0, 8, 16, 8, 8, 8, 8, 16, 8, 8, 0, 16, 8, 4, 0, 12, 4, 8, 0, 12, 8, 8, 8, 16, 12, 12, 24, 20, 16, 32, 16, 16, 24, 20, 0, 36, 8, 16, 16, 24, 0, 16, 8, 12, 0, 16, 16, 24, 24, 16, 8, 16, 8, 40, 12, 20, 24, 16, 8, 32, 16, 24, 16, 24, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![14, 0, 4, -3; 0, 14, 3, 4; 4, 3, 16, 0; -3, 4, 0, 16]
    !![16, 0, -4, 3; 0, 16, -3, -4; -4, -3, 14, 0; 3, -4, 0, 14]
    !![1, 0, 2/7, -3/14; 0, 1, 3/14, 2/7; 0, 0, 1, 0; 0, 0, 0, 1]
    ![14, 14, 199/14, 199/14] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 4, 4, 0, 0, 4, 4, 0, 4, 4, 8, 0, 4, 4, 0, 4, 8, 4, 8, 0, 0, 0, 8, 4, 12, 4, 12, 8, 0, 8, 12, 4, 12, 4, 8, 8, 16, 0, 12, 20, 12, 8, 16, 8, 8, 4, 4, 4, 4, 8, 12, 12, 16, 8, 24, 0, 12, 16, 20, 8, 20, 8, 4, 16, 20, 8, 24, 16, 12, 16, 20, 12, 20, 4, 20, 8, 28, 12, 24, 16, 8, 12, 28, 16, 44, 20, 20, 16, 16, 12, 32, 8, 24, 16, 24, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![14, 0, -5, 0; 0, 14, 0, -5; -5, 0, 16, 0; 0, -5, 0, 16]
    !![16, 0, 5, 0; 0, 16, 0, 5; 5, 0, 14, 0; 0, 5, 0, 14]
    !![1, 0, -5/14, 0; 0, 1, 0, -5/14; 0, 0, 1, 0; 0, 0, 0, 1]
    ![14, 14, 199/14, 199/14] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 4, 4, 0, 4, 0, 0, 0, 4, 8, 4, 8, 8, 0, 8, 0, 0, 0, 0, 0, 4, 8, 12, 4, 8, 0, 4, 8, 8, 8, 24, 8, 8, 16, 16, 0, 8, 0, 0, 0, 12, 8, 16, 12, 8, 0, 12, 8, 16, 8, 24, 16, 12, 8, 16, 8, 0, 12, 16, 4, 24, 0, 8, 16, 12, 16, 36, 16, 16, 24, 8, 16, 24, 8, 24, 8, 16, 8, 16, 16, 12, 8, 16, 16, 28, 16, 28, 24, 20, 16, 32, 16, 28, 8, 28, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![16, 0, -5, -8; 0, 16, -8, -5; -5, -8, 18, 5; -8, -5, 5, 18]
    !![18, 5, 5, 8; 5, 18, 8, 5; 5, 8, 16, 0; 8, 5, 0, 16]
    !![1, 0, -5/16, -1/2; 0, 1, -1/2, -5/16; 0, 0, 1, 0; 0, 0, 0, 1]
    ![16, 16, 199/16, 199/16] ![4, 4, 4, 4]
    [1, 0, 0, 0, 0, 0, 0, 0, 4, 8, 0, 0, 8, 4, 0, 0, 4, 0, 8, 0, 0, 0, 8, 4, 8, 8, 4, 0, 12, 8, 0, 8, 12, 0, 8, 12, 8, 0, 16, 8, 12, 8, 8, 0, 8, 16, 4, 8, 8, 0, 8, 24, 4, 0, 24, 8, 12, 8, 16, 0, 32, 0, 8, 8, 20, 20, 16, 16, 16, 8, 20, 8, 20, 8, 24, 8, 16, 8, 16, 16, 24, 32, 24, 8, 16, 0, 8, 24, 24, 12, 32, 16, 12, 8, 16, 8, 24, 0, 32, 24, 20, 8, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, -1, 4; 0, 12, -4, -1; -1, -4, 18, 0; 4, -1, 0, 18]
    !![18, 0, 1, -4; 0, 18, 4, 1; 1, 4, 12, 0; -4, 1, 0, 12]
    !![1, 0, -1/12, 1/3; 0, 1, -1/3, -1/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 199/12, 199/12] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 0, 4, 0, 0, 4, 0, 4, 4, 0, 4, 0, 8, 0, 8, 8, 0, 4, 4, 0, 8, 4, 4, 4, 4, 4, 12, 4, 12, 4, 4, 8, 8, 8, 8, 0, 4, 12, 8, 0, 16, 16, 8, 8, 16, 8, 12, 12, 8, 4, 12, 16, 16, 12, 16, 8, 20, 4, 16, 8, 16, 4, 12, 12, 16, 0, 28, 4, 16, 8, 8, 12, 24, 8, 24, 4, 32, 20, 20, 12, 32, 4, 4, 12, 28, 8, 36, 16, 20, 12, 24, 28, 28, 16, 12, 20, 20, 8, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 1, 0; 0, 10, 0, 1; 1, 0, 20, 0; 0, 1, 0, 20]
    !![20, 0, -1, 0; 0, 20, 0, -1; -1, 0, 10, 0; 0, -1, 0, 10]
    !![1, 0, 1/10, 0; 0, 1, 0, 1/10; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 199/10, 199/10] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 8, 0, 0, 0, 4, 8, 4, 0, 0, 8, 8, 8, 0, 0, 8, 8, 8, 0, 8, 0, 16, 0, 8, 8, 8, 0, 8, 8, 8, 0, 8, 0, 16, 4, 8, 12, 8, 4, 24, 0, 16, 0, 20, 8, 8, 8, 16, 24, 4, 16, 16, 24, 8, 24, 8, 8, 16, 8, 24, 8, 8, 8, 32, 8, 16, 16, 8, 8, 16, 12, 24, 0, 0, 8, 32, 16, 16, 8, 16, 8, 32, 12, 28, 8, 16, 24, 40, 16, 12, 32, 24, 24, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![14, 0, -7, -2; 0, 14, 2, 7; -7, 2, 18, 2; -2, 7, 2, 18]
    !![18, -2, 7, 2; -2, 18, -2, -7; 7, -2, 14, 0; 2, -7, 0, 14]
    !![1, 0, -1/2, -1/7; 0, 1, 1/7, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![14, 14, 199/14, 199/14] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 12, 0, 4, 0, 16, 0, 4, 0, 0, 8, 0, 0, 0, 0, 20, 4, 8, 0, 12, 8, 8, 8, 24, 0, 0, 8, 16, 16, 0, 0, 0, 16, 16, 16, 0, 12, 0, 16, 4, 0, 8, 16, 28, 8, 12, 0, 24, 8, 0, 12, 20, 4, 24, 16, 24, 8, 24, 0, 40, 0, 8, 16, 8, 8, 32, 8, 40, 16, 32, 16, 8, 0, 0, 8, 0, 8, 32, 8, 28, 24, 40, 24, 16, 24, 36, 16, 8, 0, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -1, 2; 0, 6, -2, -1; -1, -2, 34, 0; 2, -1, 0, 34]
    !![34, 0, 1, -2; 0, 34, 2, 1; 1, 2, 6, 0; -2, 1, 0, 6]
    !![1, 0, -1/6, 1/3; 0, 1, -1/3, -1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 199/6, 199/6] ![5, 5, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 8, 0, 4, 4, 4, 4, 4, 8, 0, 8, 4, 4, 12, 4, 4, 8, 4, 8, 4, 8, 8, 12, 4, 12, 12, 12, 4, 16, 4, 16, 0, 4, 8, 20, 4, 12, 8, 20, 0, 24, 4, 8, 8, 8, 4, 12, 8, 16, 4, 20, 0, 12, 8, 12, 12, 20, 4, 16, 12, 16, 24, 16, 16, 16, 0, 20, 4, 16, 20, 36, 16, 20, 24, 28, 16, 20, 16, 24, 12, 20, 20, 40, 20, 20, 12, 32, 12, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, -5, -4; 0, 12, 4, -5; -5, 4, 20, 0; -4, -5, 0, 20]
    !![20, 0, 5, 4; 0, 20, -4, 5; 5, -4, 12, 0; 4, 5, 0, 12]
    !![1, 0, -5/12, -1/3; 0, 1, 1/3, -5/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 199/12, 199/12] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 4, 4, 8, 4, 0, 0, 0, 4, 0, 0, 8, 8, 4, 4, 12, 4, 12, 8, 0, 0, 8, 8, 0, 4, 8, 4, 4, 4, 4, 4, 12, 0, 20, 16, 12, 4, 12, 4, 20, 8, 16, 8, 16, 12, 20, 12, 8, 4, 4, 8, 24, 4, 20, 4, 12, 16, 8, 4, 16, 16, 12, 8, 16, 8, 8, 4, 24, 20, 16, 16, 24, 24, 4, 4, 44, 12, 32, 16, 28, 8, 24, 16, 16, 8, 16, 12, 32, 8, 12, 28, 36, 16, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 5, -4; 0, 10, 4, -5; 5, 4, 24, -4; -4, -5, -4, 24]
    !![24, 4, -5, 4; 4, 24, -4, 5; -5, -4, 10, 0; 4, 5, 0, 10]
    !![1, 0, 1/2, -2/5; 0, 1, 2/5, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 199/10, 199/10] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 0, 8, 8, 0, 0, 0, 0, 0, 0, 8, 8, 8, 8, 16, 8, 8, 0, 4, 0, 8, 8, 4, 0, 8, 0, 0, 0, 8, 0, 16, 0, 24, 12, 8, 20, 8, 4, 16, 0, 16, 16, 16, 8, 16, 8, 8, 0, 0, 8, 32, 8, 16, 16, 8, 24, 16, 8, 24, 16, 8, 8, 16, 8, 16, 8, 16, 16, 8, 20, 16, 16, 0, 8, 40, 16, 36, 24, 16, 8, 20, 12, 16, 8, 12, 0, 32, 0, 16, 32, 32, 16, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g13 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 0, 0; -1, 12, 4, 1; 0, 4, 36, 9; 0, 1, 9, 52]
    !![104, 9, -1, 0; 9, 18, -2, 0; -1, -2, 6, -1; 0, 0, -1, 4]
    !![1, -1/2, 0, 0; 0, 1, 8/23, 2/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 796/23, 199/4] ![10, 4, 2, 2]
    [1, 2, 0, 0, 2, 0, 4, 0, 4, 2, 0, 0, 4, 0, 0, 0, 2, 0, 6, 4, 4, 0, 8, 2, 4, 2, 10, 12, 4, 0, 8, 4, 8, 10, 12, 10, 10, 8, 4, 12, 12, 0, 8, 8, 12, 4, 4, 2, 16, 8, 16, 18, 10, 14, 16, 4, 16, 4, 24, 4, 16, 8, 16, 8, 20, 8, 10, 12, 12, 8, 20, 4, 18, 12, 12, 16, 20, 8, 16, 6, 18, 22, 24, 12, 28, 8, 10, 24, 24, 18, 24, 8, 14, 16, 18, 20, 28, 8, 24, 16, 30, 12, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g14 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, -2, 0; 1, 20, 7, 4; -2, 7, 24, -1; 0, 4, -1, 26]
    !![54, -5, 6, 1; -5, 12, -4, -2; 6, -4, 10, 1; 1, -2, 1, 8]
    !![1, 1/4, -1/2, 0; 0, 1, 30/79, 16/79; 0, 0, 1, -1/8; 0, 0, 0, 1]
    ![4, 79/4, 1592/79, 199/8] ![7, 3, 3, 2]
    [1, 0, 2, 0, 0, 0, 0, 0, 2, 0, 2, 2, 4, 4, 2, 6, 6, 2, 2, 2, 6, 4, 4, 2, 10, 6, 4, 2, 8, 6, 8, 6, 8, 4, 2, 6, 10, 4, 12, 4, 10, 2, 14, 2, 12, 12, 6, 6, 18, 8, 12, 6, 10, 2, 18, 10, 8, 12, 10, 12, 22, 8, 8, 18, 16, 12, 24, 4, 14, 16, 14, 10, 20, 8, 18, 12, 18, 12, 18, 14, 20, 14, 10, 10, 26, 20, 22, 8, 30, 10, 32, 16, 20, 18, 10, 6, 30, 12, 14, 16, 28, 12, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g15 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![10, -3, -3, 4; -3, 12, -2, -5; -3, -2, 16, -2; 4, -5, -2, 28]
    !![24, 6, 5, -2; 6, 20, 4, 3; 5, 4, 14, 1; -2, 3, 1, 8]
    !![1, -3/10, -3/10, 2/5; 0, 1, -29/111, -38/111; 0, 0, 1, -1/8; 0, 0, 0, 1]
    ![10, 111/10, 1592/111, 199/8] ![4, 4, 3, 2]
    [1, 0, 0, 0, 0, 2, 2, 0, 4, 0, 2, 2, 2, 0, 4, 4, 4, 0, 0, 4, 8, 6, 6, 8, 8, 2, 6, 2, 8, 0, 10, 6, 6, 8, 6, 6, 12, 4, 4, 8, 6, 2, 16, 6, 12, 10, 6, 2, 20, 12, 12, 4, 12, 10, 6, 4, 12, 12, 8, 4, 22, 14, 12, 20, 16, 12, 16, 10, 16, 16, 14, 2, 24, 12, 16, 14, 24, 8, 16, 14, 18, 8, 18, 10, 32, 14, 18, 14, 18, 12, 38, 12, 24, 14, 22, 14, 34, 8, 16, 22, 28, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g16 : CountedGram 199 102 :=
  checkedPrimeGram <| checkedGram
    !![10, 3, 3, 2; 3, 12, 6, 5; 3, 6, 14, 8; 2, 5, 8, 38]
    !![22, -4, -3, 0; -4, 22, -8, -1; -3, -8, 20, -3; 0, -1, -3, 6]
    !![1, 3/10, 3/10, 1/5; 0, 1, 17/37, 44/111; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 111/10, 398/37, 199/6] ![4, 4, 4, 2]
    [1, 0, 0, 0, 0, 2, 2, 4, 2, 2, 0, 0, 4, 0, 2, 2, 0, 0, 4, 6, 6, 4, 6, 4, 8, 2, 8, 10, 4, 2, 12, 2, 8, 10, 10, 4, 12, 2, 2, 6, 14, 2, 16, 10, 10, 10, 6, 2, 16, 0, 14, 14, 12, 10, 8, 8, 18, 6, 12, 8, 22, 6, 12, 8, 22, 6, 10, 6, 14, 12, 16, 2, 22, 12, 14, 18, 18, 14, 18, 8, 24, 6, 20, 16, 28, 10, 14, 24, 16, 20, 30, 14, 30, 14, 28, 12, 30, 16, 22, 22, 24, 16, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 17 → CountedGram 199 102 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15, g16]

private noncomputable def family (i : Fin 16) : SH (Gamma0 199) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 16) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 16) (n : ℕ) (hn : n ≤ 102) :
    coeffLin 199 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 16) (Fin 16) ℤ :=
  !![0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 2, 0, 1, 1, 0, 0; 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 2, 0, 3, -1, 1, 1; 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 4, -2, 2, 0, 1; 0, 0, 4, 2, 0, 0, 0, 4, 0, 0, 2, 0, 3, -1, 3, 2; 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 4, -3, 4, -1, -1; 0, 4, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 2, -1, 0, 2; 4, 0, 0, 0, 4, 0, 2, 0, 0, 2, 0, 0, -1, 5, -1, -1; 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 0, 1, -2, 2, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 0, 2, -1, 1, 1; -8, -8, -8, -8, -8, -4, -6, -8, -4, -8, -8, -8, -4, -8, -8, -7; 4, 4, 0, 2, 0, 0, 0, 0, 4, 0, 0, 0, 3, -2, 1, 4; 0, 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 0, -2, 4, 0, -3; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 0]

private theorem sturm : (Gamma0 199).index ≤ 6 * 34 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 16, ∀ n : Fin (34 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 16, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 199 3 (family i) = ∑ j : Fin 16,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace199 : StrictTraceDelta 199 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 16 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16]
  let leftInverse : Fin 1 → Fin 16 → Fin 16 → ℤ :=
    ![![![-1982, 1962, 1183, 656, -58, 721, 324, 538, -474, 920, -1421, 1096, -642, 588, -615, 630], ![166, -2818, -459, -160, -750, -3109, -996, -1154, 386, -1400, 2833, -3512, 474, -2236, -573, -1294], ![-2040, 856, -724, 3360, 808, 2388, 672, 616, 88, 480, -1412, 2416, 168, 1648, 1188, 664], ![3810, -1542, 2543, 416, 22, -4063, 276, -470, -618, -216, 2467, 648, -1618, -356, -631, -106], ![-3736, -504, 156, 256, -728, 6324, 3136, 2232, -232, 2240, -4340, 992, 2712, 1264, 724, 2456], ![-1168, -1264, 24, 336, -112, -1400, -704, 640, 1744, 48, 1112, -144, -176, -992, 408, -512], ![-5464, 584, -548, 1968, 1272, 6260, 1936, 168, 24, 832, -3540, 1360, 1448, 800, 324, 3336], ![3548, -2948, -1750, -400, -188, -5242, -2008, -2644, 724, -608, 3106, -2032, -1948, -2216, 134, -1548], ![2654, 614, 1233, -1536, -934, -1553, -500, -378, -54, 56, 253, -168, -366, 1092, -729, -758], ![0, 0, 3856, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![1362, -1286, -1025, 592, -1322, -1583, -460, -502, 1030, 360, 4243, -1080, 126, -692, 409, -2394], ![-2162, 790, 1913, 272, 1034, 3767, 1404, 1046, -2054, 1416, -5515, 3464, 1074, 2548, -737, 2730], ![6600, -728, -1060, -1344, -1480, -1148, -1040, -632, -1192, -192, -1556, 576, -1224, 112, -668, 120], ![2852, 3060, -3426, -2656, -1364, -2590, -1688, -1708, -244, -2032, 1286, -1616, 60, -1064, 562, -1140], ![-2268, 1428, 1486, -3296, 1420, 1362, -1816, 3316, -628, 80, 86, -240, 28, 1560, -766, -532], ![-2728, 1432, -3932, 864, 1640, -708, 944, -1384, 904, -2080, 1620, -1472, -728, -2000, 636, -1592]]]
  exact fixedTrace_of_degeneracy_scaled (N := 199) (M := 199) (p := 3) (B := 102)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 15424)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace199

end Paper60.SectionSeven.Brandt.Eight199
