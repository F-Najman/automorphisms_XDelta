import CheckEightInertBase

/-! # The common inert prime 2 at level 181

The lattice data at level 181 come from the Brandt module at 181.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight181

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 181) := ⟨by decide⟩

private def g0 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 46, 1; -1, -2, 1, 92]
    !![92, 1, 2, 1; 1, 46, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 181/4, 181/2] ![7, 5, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 4, 4, 0, 0, 0, 2, 4, 6, 4, 0, 0, 4, 4, 8, 6, 8, 8, 4, 8, 4, 4, 6, 12, 4, 12, 10, 0, 12, 4, 4, 8, 0, 8, 16, 4, 16, 0, 12, 6, 18, 12, 16, 12, 12, 0, 16, 12, 20, 12, 8, 4, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 8, 3, 2; 1, 3, 24, 1; 1, 2, 1, 46]
    !![46, 1, -2, -1; 1, 24, -3, -1; -2, -3, 8, 0; -1, -1, 0, 4]
    !![1, 0, 1/4, 1/4; 0, 1, 3/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 181/8, 181/4] ![5, 4, 2, 1]
    [1, 0, 2, 0, 2, 0, 4, 0, 2, 0, 0, 0, 6, 4, 2, 2, 4, 0, 8, 4, 2, 0, 10, 6, 6, 6, 4, 2, 6, 6, 2, 2, 6, 4, 12, 12, 16, 6, 8, 14, 14, 8, 10, 4, 12, 12, 12, 10, 16, 12, 16, 2, 14, 6, 20, 8, 12, 18, 16, 8, 16, 6, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 0, 3; -3, 14, -5, -3; 0, -5, 16, 6; 3, -3, 6, 26]
    !![26, 6, 3, -3; 6, 16, 5, 0; 3, 5, 14, -3; -3, 0, -3, 8]
    !![1, -3/8, 0, 3/8; 0, 1, -40/103, -15/103; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 103/8, 1448/103, 181/8] ![4, 3, 3, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 4, 0, 2, 2, 4, 2, 4, 2, 4, 6, 2, 0, 8, 8, 2, 4, 10, 2, 6, 6, 8, 4, 12, 2, 6, 10, 8, 4, 12, 10, 6, 6, 14, 2, 16, 4, 10, 6, 10, 10, 12, 6, 8, 16, 10, 6, 14, 10, 18, 6, 14, 6, 28, 10, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 0, 3; -1, 12, 3, 0; 0, 3, 16, 2; 3, 0, 2, 24]
    !![24, 2, 0, -3; 2, 16, -3, 0; 0, -3, 12, -1; -3, 0, -1, 8]
    !![1, -1/8, 0, 3/8; 0, 1, 24/95, 3/95; 0, 0, 1, 1/8; 0, 0, 0, 1]
    ![8, 95/8, 1448/95, 181/8] ![4, 3, 2, 2]
    [1, 0, 0, 0, 2, 0, 2, 0, 2, 2, 0, 4, 6, 2, 2, 0, 4, 2, 8, 4, 6, 2, 6, 4, 10, 8, 8, 6, 4, 4, 4, 4, 8, 8, 2, 10, 14, 4, 6, 10, 10, 8, 8, 2, 16, 6, 12, 6, 16, 12, 18, 10, 14, 4, 18, 10, 14, 10, 12, 2, 20, 10, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -1, -3; 0, 12, 3, -2; -1, 3, 16, 0; -3, -2, 0, 32]
    !![32, 0, 2, 3; 0, 16, -3, 1; 2, -3, 12, 0; 3, 1, 0, 6]
    !![1, 0, -1/6, -1/2; 0, 1, 1/4, -1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 181/12, 181/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 2, 4, 2, 2, 4, 2, 0, 2, 4, 2, 6, 2, 4, 4, 6, 2, 10, 6, 8, 8, 6, 4, 10, 6, 8, 12, 4, 6, 14, 4, 12, 4, 12, 6, 10, 4, 12, 8, 12, 2, 16, 8, 18, 8, 16, 8, 14, 4, 18, 10, 12, 4, 18, 8, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![14, 7, 7, -6; 7, 16, 3, 3; 7, 3, 18, 4; -6, 3, 4, 22]
    !![32, -14, -13, 13; -14, 18, 4, -7; -13, 4, 16, -7; 13, -7, -7, 14]
    !![1, 1/2, 1/2, -3/7; 0, 1, -1/25, 12/25; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![14, 25/2, 362/25, 181/14] ![4, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 2, 4, 4, 4, 4, 4, 2, 2, 0, 4, 0, 4, 0, 4, 4, 8, 4, 12, 6, 6, 8, 6, 2, 8, 2, 8, 8, 4, 10, 16, 8, 12, 8, 12, 4, 8, 0, 8, 8, 8, 4, 16, 12, 18, 16, 14, 8, 16, 8, 14, 4, 10, 4, 24, 8, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![10, -3, 3, -1; -3, 14, -5, 3; 3, -5, 16, 3; -1, 3, 3, 20]
    !![20, 3, -3, 1; 3, 16, 5, -3; -3, 5, 14, -3; 1, -3, -3, 10]
    !![1, -3/10, 3/10, -1/10; 0, 1, -41/131, 27/131; 0, 0, 1, 3/10; 0, 0, 0, 1]
    ![10, 131/10, 1810/131, 181/10] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 2, 0, 2, 2, 2, 6, 0, 0, 0, 6, 8, 6, 2, 2, 2, 8, 8, 2, 0, 4, 0, 4, 6, 12, 4, 18, 8, 14, 2, 8, 0, 8, 4, 6, 4, 12, 4, 20, 12, 8, 16, 4, 6, 18, 2, 4, 12, 12, 10, 16, 12, 18, 10, 10, 14, 30, 10, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![10, 5, 0, 3; 5, 12, 3, 0; 0, 3, 20, -10; 3, 0, -10, 24]
    !![24, -10, 0, -3; -10, 20, -3, 0; 0, -3, 12, 5; -3, 0, 5, 10]
    !![1, 1/2, 0, 3/10; 0, 1, 6/19, -3/19; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![10, 19/2, 362/19, 181/10] ![4, 3, 2, 2]
    [1, 0, 0, 0, 0, 2, 4, 0, 0, 0, 2, 0, 4, 4, 4, 8, 4, 0, 8, 6, 6, 4, 4, 6, 4, 4, 4, 0, 8, 4, 8, 4, 8, 0, 12, 6, 12, 2, 6, 12, 14, 8, 16, 8, 12, 14, 6, 10, 24, 6, 12, 0, 12, 4, 20, 12, 16, 16, 8, 12, 20, 8, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![10, -5, 5, -3; -5, 14, -7, -2; 5, -7, 20, -8; -3, -2, -8, 24]
    !![24, 8, -2, 3; 8, 20, 7, 5; -2, 7, 14, 5; 3, 5, 5, 10]
    !![1, -1/2, 1/2, -3/10; 0, 1, -9/23, -7/23; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![10, 23/2, 362/23, 181/10] ![4, 3, 3, 2]
    [1, 0, 0, 0, 0, 2, 0, 4, 0, 0, 6, 0, 4, 0, 8, 4, 0, 8, 0, 2, 10, 8, 0, 2, 12, 0, 4, 4, 12, 0, 16, 0, 4, 4, 16, 2, 8, 10, 10, 4, 14, 0, 20, 12, 4, 14, 10, 6, 20, 6, 4, 16, 12, 12, 8, 16, 16, 4, 4, 12, 32, 12, 4]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![10, 3, 1, 0; 3, 10, 0, -1; 1, 0, 20, 6; 0, -1, 6, 20]
    !![20, -6, -1, 0; -6, 20, 0, 1; -1, 0, 10, -3; 0, 1, -3, 10]
    !![1, 3/10, 1/10, 0; 0, 1, -3/91, -10/91; 0, 0, 1, 3/10; 0, 0, 0, 1]
    ![10, 91/10, 1810/91, 181/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 2, 0, 0, 4, 0, 0, 2, 6, 8, 8, 0, 8, 4, 8, 4, 4, 0, 4, 2, 2, 4, 10, 2, 16, 10, 16, 0, 4, 2, 8, 0, 4, 8, 12, 8, 20, 8, 12, 20, 4, 8, 20, 4, 6, 4, 10, 4, 20, 20, 18, 16, 10, 12, 28, 4, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 0, -1; 0, 16, 1, 5; 0, 1, 34, -11; -1, 5, -11, 36]
    !![92, -1, 1, 3; -1, 12, -1, -2; 1, -1, 6, 2; 3, -2, 2, 6]
    !![1, 0, 0, -1/2; 0, 1, 1/16, 5/16; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![2, 16, 543/16, 181/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 0, 0, 4, 0, 0, 0, 2, 6, 8, 0, 4, 8, 0, 4, 14, 6, 14, 8, 8, 0, 12, 4, 6, 24, 0, 4, 10, 4, 12, 0, 12, 8, 12, 4, 16, 0, 16, 2, 16, 6, 12, 18, 16, 4, 4, 4, 16, 8, 12, 0, 24, 4, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, 0, 0; 1, 18, -8, 3; 0, -8, 24, -9; 0, 3, -9, 26]
    !![46, -3, -1, 0; -3, 12, 4, 0; -1, 4, 10, 3; 0, 0, 3, 8]
    !![1, 1/4, 0, 0; 0, 1, -32/71, 12/71; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![4, 71/4, 1448/71, 181/8] ![5, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 0, 2, 2, 2, 0, 4, 4, 6, 6, 4, 0, 6, 6, 8, 6, 2, 4, 6, 4, 4, 0, 4, 4, 12, 8, 10, 4, 10, 8, 14, 2, 2, 4, 12, 6, 14, 6, 12, 14, 8, 10, 20, 4, 8, 8, 14, 10, 20, 14, 20, 10, 8, 6, 20, 8, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![6, -2, 1, 0; -2, 12, -4, -1; 1, -4, 12, -5; 0, -1, -5, 48]
    !![32, 5, -1, 0; 5, 18, 6, 1; -1, 6, 18, 2; 0, 1, 2, 4]
    !![1, -1/3, 1/6, 0; 0, 1, -11/34, -3/34; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 34/3, 181/17, 181/4] ![4, 3, 3, 1]
    [1, 0, 0, 2, 0, 0, 4, 2, 4, 0, 4, 2, 4, 0, 2, 0, 6, 0, 2, 0, 2, 0, 14, 2, 6, 8, 2, 10, 8, 6, 6, 4, 8, 2, 10, 6, 16, 8, 14, 16, 14, 0, 8, 2, 8, 16, 10, 6, 10, 12, 20, 6, 16, 14, 20, 2, 10, 14, 18, 12, 20, 10, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g13 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![10, -5, -1, -3; -5, 12, 3, 0; -1, 3, 16, -2; -3, 0, -2, 24]
    !![24, 10, 0, 3; 10, 20, -3, 1; 0, -3, 12, 1; 3, 1, 1, 8]
    !![1, -1/2, -1/10, -3/10; 0, 1, 5/19, -3/19; 0, 0, 1, -1/8; 0, 0, 0, 1]
    ![10, 19/2, 1448/95, 181/8] ![4, 3, 2, 2]
    [1, 0, 0, 0, 0, 2, 4, 0, 2, 0, 0, 2, 6, 0, 4, 2, 6, 2, 6, 4, 6, 4, 6, 6, 4, 10, 6, 6, 6, 4, 6, 6, 6, 4, 6, 4, 14, 2, 6, 16, 14, 4, 8, 2, 18, 12, 6, 8, 18, 8, 14, 4, 16, 6, 20, 4, 14, 14, 12, 10, 22, 14, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g14 : CountedGram 181 62 :=
  checkedPrimeGram <| checkedGram
    !![10, 2, 1, -3; 2, 10, 3, 2; 1, 3, 16, 8; -3, 2, 8, 28]
    !![20, -4, -2, 3; -4, 20, -3, -1; -2, -3, 14, -4; 3, -1, -4, 8]
    !![1, 1/5, 1/10, -3/10; 0, 1, 7/24, 13/48; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 48/5, 181/12, 181/8] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 4, 0, 2, 0, 4, 0, 8, 2, 6, 4, 4, 2, 6, 8, 4, 2, 4, 4, 4, 6, 8, 4, 16, 8, 8, 6, 6, 2, 10, 8, 2, 12, 14, 0, 14, 6, 16, 12, 6, 10, 14, 4, 4, 8, 14, 8, 20, 6, 18, 12, 12, 8, 30, 8, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 15 → CountedGram 181 62 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]

private noncomputable def family (i : Fin 14) : SH (Gamma0 181) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 14) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 14) (n : ℕ) (hn : n ≤ 62) :
    coeffLin 181 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-4, -2, -2, -4, -4, -4, -4, -4, -4, 0, -2, -6, -4, -2; 2, 2, 0, 0, 0, 2, 0, 0, 0, 0, 2, 2, 0, 2; 2, 0, 0, 2, 4, 0, 0, 0, 0, -2, 0, 4, 2, 0; 0, 0, 2, 2, 0, 0, 4, 0, 0, 2, 0, 0, 2, 0; 0, 0, 2, 0, 0, 0, 0, 0, 2, 2, 0, -1, 0, 1; 0, 2, 0, 0, 0, 2, 0, 0, 4, 0, 2, 0, 0, 4; 0, 0, 0, 2, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 2, 1, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0, -2; 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2]

private theorem sturm : (Gamma0 181).index ≤ 6 * 31 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 14, ∀ n : Fin (31 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 14, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 181 2 (family i) = ∑ j : Fin 14,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace181 : StrictTraceDelta 181 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 14 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  let leftInverse : Fin 1 → Fin 14 → Fin 14 → ℤ :=
    ![![![-186, 128, -38, 90, 88, 28, 52, 24, 40, 16, -54, 30, -8, -48], ![-324, -252, 90, 54, -72, 144, 360, 108, 198, -288, -108, -108, 90, 162], ![294, 124, -52, 72, -16, -172, -412, -132, -238, 272, 162, 78, -82, -114], ![-444, -116, 134, 18, 8, 32, 152, 12, 146, -136, -108, -12, 14, 30], ![21, 32, -77, -45, 76, 34, 94, 60, 64, 4, 27, 21, 52, -12], ![-306, -60, -48, 108, -48, 132, 60, 36, 150, -48, -54, -90, -30, 90], ![99, -204, 15, 27, -12, 114, 42, 36, 78, -12, -27, -9, 114, 90], ![-45, -12, 39, 27, 12, -6, 66, -36, 30, 12, -27, 63, -6, 18], ![207, 156, -21, -81, 60, -138, -102, -72, -174, 60, 81, -9, -30, -126], ![240, 16, -52, -36, -16, -64, -88, -24, -76, 56, 0, 24, -28, -60], ![210, 104, -14, -126, -104, -92, -140, -48, -116, 40, 54, -6, -20, -12], ![492, 148, -22, -90, -40, -160, -328, -60, -298, 248, 108, 60, -70, -150], ![-306, -60, -48, -108, -48, 132, 276, 36, 150, -264, -54, -90, -30, 90], ![72, 12, 42, 54, 96, -48, -120, 36, -30, 96, 0, 72, 6, -18]]]
  exact fixedTrace_of_degeneracy_scaled (N := 181) (M := 181) (p := 2) (B := 62)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 432)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace181

end Paper60.SectionSeven.Brandt.Eight181
