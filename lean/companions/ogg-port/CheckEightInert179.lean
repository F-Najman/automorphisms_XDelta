import CheckEightInertBase

/-! # The common inert prime 2 at level 179

The lattice data at level 179 come from the Brandt module at 179.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight179

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 179) := ⟨by decide⟩

private def g0 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 90, 0; 0, 1, 0, 90]
    !![90, 0, -1, 0; 0, 90, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 179/2, 179/2] ![7, 7, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0, 4, 0, 8, 0, 4, 8, 0, 0, 8, 8, 0, 0, 0, 16, 16, 8, 16, 20, 12, 24, 24, 8, 16, 16, 16, 8, 24, 0, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 46, 1; 2, 1, 1, 46]
    !![46, 1, -1, -2; 1, 46, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 179/4, 179/4] ![5, 5, 1, 1]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 4, 0, 4, 0, 8, 0, 0, 8, 8, 0, 16, 8, 8, 8, 8, 0, 4, 16, 8, 8, 12, 8, 16, 0, 8, 8, 8, 0, 8, 12, 8, 12, 24, 8, 28, 20, 16, 8, 8, 16, 16, 12, 16, 8, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -3, -2; 0, 8, 2, -3; -3, 2, 24, 0; -2, -3, 0, 24]
    !![24, 0, 3, 2; 0, 24, -2, 3; 3, -2, 8, 0; 2, 3, 0, 8]
    !![1, 0, -3/8, -1/4; 0, 1, 1/4, -3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 179/8, 179/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 4, 4, 4, 4, 4, 0, 4, 8, 8, 4, 4, 4, 12, 8, 4, 4, 8, 4, 4, 4, 8, 12, 8, 4, 12, 4, 8, 8, 12, 8, 12, 4, 4, 8, 12, 4, 16, 4, 8, 8, 20, 4, 16, 8, 16, 16, 8, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![14, -6, 0, -3; -6, 16, -3, 0; 0, -3, 14, 6; -3, 0, 6, 16]
    !![16, 6, 0, 3; 6, 14, 3, 0; 0, 3, 16, -6; 3, 0, -6, 14]
    !![1, -3/7, 0, -3/14; 0, 1, -21/94, -9/94; 0, 0, 1, 3/7; 0, 0, 0, 1]
    ![14, 94/7, 1253/94, 179/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 4, 4, 8, 0, 4, 0, 8, 4, 4, 4, 0, 0, 8, 4, 8, 4, 12, 0, 8, 8, 12, 8, 4, 12, 16, 4, 12, 8, 12, 0, 12, 12, 4, 16, 4, 8, 16, 4, 8, 8, 16, 8, 12, 4, 16, 12, 12, 12, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, -3, -2; 0, 12, 2, -3; -3, 2, 16, 0; -2, -3, 0, 16]
    !![16, 0, 3, 2; 0, 16, -2, 3; 3, -2, 12, 0; 2, 3, 0, 12]
    !![1, 0, -1/4, -1/6; 0, 1, 1/6, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 179/12, 179/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 0, 4, 0, 0, 4, 8, 0, 0, 4, 8, 8, 0, 4, 0, 8, 4, 4, 8, 4, 4, 4, 4, 0, 16, 4, 12, 0, 16, 4, 4, 8, 12, 12, 8, 4, 20, 8, 8, 12, 16, 4, 16, 8, 12, 0, 8, 16, 20, 20, 12, 8, 4, 8, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -3, -2; 0, 6, 2, -3; -3, 2, 32, 0; -2, -3, 0, 32]
    !![32, 0, 3, 2; 0, 32, -2, 3; 3, -2, 6, 0; 2, 3, 0, 6]
    !![1, 0, -1/2, -1/3; 0, 1, 1/3, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 179/6, 179/6] ![4, 4, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 8, 8, 8, 0, 0, 0, 8, 8, 8, 12, 0, 0, 12, 0, 0, 20, 0, 16, 0, 20, 8, 8, 8, 12, 16, 8, 0, 16, 8, 16, 0, 8, 0, 12, 8, 12, 8, 8, 8, 20, 16, 16, 8, 12, 0, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![14, 0, -1, 4; 0, 14, -4, -1; -1, -4, 14, 0; 4, -1, 0, 14]
    !![14, 0, 1, -4; 0, 14, 4, 1; 1, 4, 14, 0; -4, 1, 0, 14]
    !![1, 0, -1/14, 2/7; 0, 1, -2/7, -1/14; 0, 0, 1, 0; 0, 0, 0, 1]
    ![14, 14, 179/14, 179/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 8, 0, 0, 4, 0, 0, 4, 8, 4, 8, 0, 12, 0, 4, 0, 0, 0, 8, 0, 12, 8, 8, 0, 4, 0, 8, 16, 0, 24, 28, 8, 8, 0, 12, 0, 8, 8, 8, 8, 0, 0, 24, 16, 16, 20, 12, 8, 12, 0, 16, 12, 8, 8, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 1, 0; 0, 10, 0, 1; 1, 0, 18, 0; 0, 1, 0, 18]
    !![18, 0, -1, 0; 0, 18, 0, -1; -1, 0, 10, 0; 0, -1, 0, 10]
    !![1, 0, 1/10, 0; 0, 1, 0, 1/10; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 179/10, 179/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 4, 4, 0, 0, 4, 8, 4, 0, 0, 12, 0, 12, 0, 8, 0, 8, 8, 4, 4, 8, 8, 4, 4, 8, 8, 0, 8, 20, 0, 0, 4, 20, 8, 8, 4, 16, 12, 8, 8, 16, 8, 8, 20, 20, 0, 20, 0, 24, 12, 24, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, -5, -4; 0, 10, 4, 5; -5, 4, 22, 4; -4, 5, 4, 22]
    !![22, -4, 5, 4; -4, 22, -4, -5; 5, -4, 10, 0; 4, -5, 0, 10]
    !![1, 0, -1/2, -2/5; 0, 1, 2/5, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 179/10, 179/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 0, 4, 8, 8, 0, 0, 0, 0, 0, 4, 0, 12, 8, 16, 8, 8, 8, 4, 0, 8, 0, 12, 0, 0, 8, 0, 0, 12, 0, 0, 12, 20, 16, 16, 4, 24, 4, 16, 8, 16, 16, 16, 0, 4, 8, 20, 16, 8, 16, 16, 8, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, 1, -6; 0, 12, -6, 1; 1, -6, 18, -1; -6, 1, -1, 18]
    !![18, -1, -1, 6; -1, 18, 6, -1; -1, 6, 12, 0; 6, -1, 0, 12]
    !![1, 0, 1/12, -1/2; 0, 1, -1/2, 1/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 179/12, 179/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 0, 0, 8, 0, 0, 4, 0, 8, 0, 8, 4, 8, 4, 0, 8, 0, 0, 4, 0, 8, 0, 16, 8, 12, 16, 8, 0, 4, 8, 8, 0, 12, 4, 16, 0, 8, 16, 8, 28, 0, 16, 12, 0, 12, 8, 16, 8, 20, 8, 16, 8, 12, 8, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![18, 9, 9, 8; 9, 18, -1, 0; 9, -1, 20, -1; 8, 0, -1, 18]
    !![36, -19, -18, -17; -19, 20, 10, 9; -18, 10, 18, 9; -17, 9, 9, 18]
    !![1, 1/2, 1/2, 4/9; 0, 1, -11/27, -8/27; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![18, 27/2, 358/27, 179/18] ![4, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 0, 0, 0, 12, 0, 12, 0, 0, 0, 0, 0, 12, 12, 24, 24, 12, 12, 0, 0, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 24, 24, 0, 24, 24, 0, 24, 24, 12, 0, 12, 0, 24, 0, 24, 0, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 1, 0; 0, 6, 0, 1; 1, 0, 30, 0; 0, 1, 0, 30]
    !![30, 0, -1, 0; 0, 30, 0, -1; -1, 0, 6, 0; 0, -1, 0, 6]
    !![1, 0, 1/6, 0; 0, 1, 0, 1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 179/6, 179/6] ![4, 4, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 12, 0, 4, 8, 4, 8, 0, 8, 0, 4, 4, 0, 12, 8, 12, 12, 8, 16, 0, 12, 0, 8, 8, 4, 12, 8, 8, 24, 0, 24, 4, 16, 0, 20, 0, 4, 16, 8, 0, 20, 0, 16, 8, 12, 4, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, 5, -6; 0, 12, 6, 5; 5, 6, 20, 0; -6, 5, 0, 20]
    !![20, 0, -5, 6; 0, 20, -6, -5; -5, -6, 12, 0; 6, -5, 0, 12]
    !![1, 0, 5/12, -1/2; 0, 1, 1/2, 5/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 179/12, 179/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 0, 0, 0, 8, 8, 4, 0, 0, 4, 0, 0, 0, 0, 8, 8, 16, 8, 12, 4, 0, 8, 0, 4, 12, 0, 0, 8, 4, 0, 16, 8, 4, 8, 16, 16, 16, 0, 24, 0, 16, 8, 12, 16, 20, 0, 8, 8, 12, 16, 24, 8, 12, 4, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g13 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 0, 0; -1, 24, -11, 6; 0, -11, 28, 1; 0, 6, 1, 32]
    !![92, 5, 2, -1; 5, 10, 4, -2; 2, 4, 8, -1; -1, -2, -1, 6]
    !![1, -1/2, 0, 0; 0, 1, -22/47, 12/47; 0, 0, 1, 1/6; 0, 0, 0, 1]
    ![2, 47/2, 1074/47, 179/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 4, 0, 6, 8, 4, 8, 8, 0, 4, 4, 4, 4, 12, 6, 4, 4, 4, 2, 12, 2, 12, 4, 8, 8, 10, 4, 8, 10, 16, 4, 10, 12, 8, 8, 12, 6, 16, 6, 12, 10, 16, 0, 24, 8, 14, 12, 16, 2, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g14 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, -1; 0, 14, -6, 5; 1, -6, 22, 4; -1, 5, 4, 34]
    !![46, -2, -3, 2; -2, 16, 5, -3; -3, 5, 10, -2; 2, -3, -2, 6]
    !![1, 0, 1/4, -1/4; 0, 1, -3/7, 5/14; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![4, 14, 537/28, 179/6] ![5, 3, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 2, 2, 4, 0, 2, 4, 2, 2, 6, 0, 4, 6, 2, 8, 2, 4, 2, 10, 8, 2, 8, 8, 4, 14, 0, 14, 4, 12, 4, 10, 2, 6, 14, 14, 2, 16, 6, 10, 8, 14, 6, 22, 2, 10, 6, 14, 4, 14, 8, 18, 14, 14, 2, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g15 : CountedGram 179 60 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, 1, -3; -1, 8, 2, 3; 1, 2, 16, 4; -3, 3, 4, 48]
    !![32, 4, -3, 2; 4, 24, -3, -1; -3, -3, 12, -1; 2, -1, -1, 4]
    !![1, -1/6, 1/6, -1/2; 0, 1, 13/47, 15/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 716/47, 179/4] ![4, 4, 2, 1]
    [1, 0, 0, 2, 2, 0, 2, 0, 4, 0, 4, 2, 4, 0, 4, 2, 2, 6, 6, 0, 4, 2, 2, 0, 6, 2, 12, 4, 6, 0, 10, 10, 14, 6, 4, 8, 8, 14, 18, 4, 6, 10, 18, 8, 10, 14, 12, 4, 16, 8, 14, 14, 8, 6, 18, 10, 14, 6, 18, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 16 → CountedGram 179 60 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14, g15]

private noncomputable def family (i : Fin 15) : SH (Gamma0 179) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 15) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 15) (n : ℕ) (hn : n ≤ 60) :
    coeffLin 179 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 15) (Fin 15) ℤ :=
  !![-8, -4, -8, -8, -8, -8, -8, -8, -8, -8, -8, -8, -4, -8, -8; 8, 0, 4, 4, 0, 0, 0, 0, 0, 0, 0, 0, -2, 4, 6; 0, 4, 0, 0, 0, 8, 0, 0, 8, 0, 0, 0, 4, -4, 0; 0, 4, 0, 4, 8, 0, 0, 0, 0, 0, 0, 0, 4, 0, 2; 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 4, 0, 0, 1, 3; 0, 0, 4, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 3, 2; 0, 0, 0, 0, 0, 4, 0, 4, 0, 12, 0, 0, 0, -1, 0; 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 8, 0, 1, 0; 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0, 3, 3; 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 4, 2, -1, 1; 0, 0, 0, 0, 0, 0, 0, 8, 0, 0, 4, 0, 0, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, -4; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -4, 0, -4]

private theorem sturm : (Gamma0 179).index ≤ 6 * 30 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 15, ∀ n : Fin (30 + 1),
    ((4 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 15, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 179 2 (family i) = ∑ j : Fin 15,
      ((A j i : ℂ) / ((4 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace179 : StrictTraceDelta 179 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 15 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15]
  let leftInverse : Fin 1 → Fin 15 → Fin 15 → ℤ :=
    ![![![-128, 404, -32, -148, -148, -14, -132, -150, -116, 218, -234, 352, 152, 100, 0], ![-160, -144, -40, 228, -8, 12, 12, -40, 32, -52, 32, -32, 72, -52, 0], ![-4, 728, 176, -484, -484, -100, -336, -296, -188, 512, -424, 896, 580, 276, 0], ![60, -300, -280, -56, 180, 84, 84, 192, -12, -128, -12, -224, -204, -128, 0], ![466, -560, 28, -136, -18, -91, -32, 87, -46, -471, 249, -780, -192, -294, -236], ![-14, -284, -92, 194, 194, 63, 240, 85, 50, -155, 109, -286, -212, -96, 0], ![-46, -124, -100, -138, 98, -29, -88, 77, -38, -71, 21, -198, -56, -12, 0], ![-146, 140, 52, 34, 34, -51, 8, -125, -18, 103, -77, 254, 48, 44, 0], ![-134, 80, -4, 188, 70, 131, 72, -63, 74, -17, 15, 44, -40, 42, 0], ![6, -148, -28, 18, 18, -27, 32, 31, 46, -1, -13, -46, -44, -60, 0], ![-518, 820, 136, -20, -138, 89, -88, -277, -38, 637, -451, 1100, 416, 342, 236], ![74, 220, 48, -132, -250, 21, -156, -129, -62, 145, -3, 180, 244, 86, 0], ![280, 16, -48, -104, -104, -80, -80, -48, -56, 32, -56, 56, -8, 32, 0], ![64, -320, 16, 192, 192, -52, 184, 252, 176, -404, 412, -648, -312, -168, 0], ![104, -520, 144, 312, 312, 4, 240, 380, 168, -332, 404, -640, -448, -96, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 179) (M := 179) (p := 2) (B := 60)
    (by decide) (by decide) family q coeff_family A (d := 4) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 944)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace179

end Paper60.SectionSeven.Brandt.Eight179
