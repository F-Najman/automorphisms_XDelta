import CheckEightInertBase

/-! # The common inert prime 2 at level 173

The lattice data at level 173 come from the Brandt module at 173.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight173

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 173) := ⟨by decide⟩

private def g0 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 44, 1; -1, -2, 1, 88]
    !![88, 1, 2, 1; 1, 44, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 173/4, 173/2] ![7, 5, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 4, 4, 0, 0, 0, 2, 4, 6, 4, 0, 0, 8, 4, 8, 10, 0, 12, 8, 4, 4, 4, 6, 8, 16, 4, 6, 8, 8, 4, 4, 4, 4, 16, 16, 8, 8, 0, 16, 10, 22, 8, 12, 4, 16, 8, 20, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 8, -1, 2; 1, -1, 22, 0; 1, 2, 0, 44]
    !![44, 0, -2, -1; 0, 22, 1, -1; -2, 1, 8, 0; -1, -1, 0, 4]
    !![1, 0, 1/4, 1/4; 0, 1, -1/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 173/8, 173/4] ![5, 3, 2, 1]
    [1, 0, 2, 0, 2, 0, 4, 0, 2, 0, 0, 2, 6, 0, 4, 2, 4, 6, 6, 2, 2, 2, 8, 2, 8, 6, 6, 2, 6, 6, 4, 6, 8, 6, 12, 12, 14, 10, 10, 6, 10, 4, 16, 8, 16, 14, 6, 8, 18, 4, 24, 18, 12, 6, 14, 10, 14, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 0, -1; -3, 12, -1, 0; 0, -1, 16, 6; -1, 0, 6, 24]
    !![24, 6, 0, 1; 6, 16, 1, 0; 0, 1, 12, -3; 1, 0, -3, 8]
    !![1, -3/8, 0, -1/8; 0, 1, -8/87, -1/29; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 87/8, 1384/87, 173/8] ![4, 3, 2, 2]
    [1, 0, 0, 0, 2, 0, 2, 2, 2, 0, 0, 0, 6, 4, 4, 4, 6, 4, 6, 4, 4, 6, 4, 2, 8, 4, 8, 0, 8, 6, 6, 8, 8, 6, 6, 10, 16, 8, 8, 8, 14, 2, 16, 2, 10, 14, 6, 6, 18, 6, 14, 14, 14, 6, 12, 6, 10, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 0, -1; -1, 14, 7, 1; 0, 7, 16, 2; -1, 1, 2, 22]
    !![22, 2, -1, 1; 2, 16, -7, 0; -1, -7, 14, -1; 1, 0, -1, 8]
    !![1, -1/8, 0, -1/8; 0, 1, 56/111, 7/111; 0, 0, 1, 1/8; 0, 0, 0, 1]
    ![8, 111/8, 1384/111, 173/8] ![3, 3, 3, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 4, 0, 2, 4, 6, 2, 2, 0, 4, 4, 2, 2, 6, 10, 8, 0, 14, 10, 4, 2, 6, 2, 8, 4, 4, 10, 12, 6, 16, 2, 8, 12, 10, 6, 12, 8, 12, 4, 8, 6, 18, 4, 18, 12, 10, 14, 12, 10, 16, 10, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![10, -3, 3, -3; -3, 12, -5, 3; 3, -5, 18, 3; -3, 3, 3, 20]
    !![20, 3, -3, 3; 3, 18, 5, -3; -3, 5, 12, -3; 3, -3, -3, 10]
    !![1, -3/10, 3/10, -3/10; 0, 1, -41/111, 7/37; 0, 0, 1, 3/10; 0, 0, 0, 1]
    ![10, 111/10, 1730/111, 173/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 2, 2, 0, 2, 2, 4, 2, 2, 2, 4, 6, 4, 2, 8, 4, 6, 0, 4, 6, 8, 2, 4, 8, 8, 4, 12, 4, 12, 6, 4, 6, 10, 4, 6, 6, 18, 4, 16, 6, 12, 14, 12, 8, 16, 8, 10, 8, 18, 6, 22, 14, 20, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![10, 3, -3, 0; 3, 10, 0, 3; -3, 0, 20, 6; 0, 3, 6, 20]
    !![20, -6, 3, 0; -6, 20, 0, -3; 3, 0, 10, -3; 0, -3, -3, 10]
    !![1, 3/10, -3/10, 0; 0, 1, 9/91, 30/91; 0, 0, 1, 3/10; 0, 0, 0, 1]
    ![10, 91/10, 1730/91, 173/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 2, 0, 0, 4, 0, 4, 2, 6, 8, 4, 0, 4, 4, 12, 6, 4, 4, 4, 0, 10, 2, 10, 0, 12, 4, 8, 2, 4, 8, 16, 4, 8, 10, 16, 8, 18, 0, 8, 12, 12, 16, 20, 8, 4, 8, 10, 8, 22, 16, 10, 14, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -3, 1; 0, 12, -1, -6; -3, -1, 16, 0; 1, -6, 0, 32]
    !![32, 0, 6, -1; 0, 16, 1, 3; 6, 1, 12, 0; -1, 3, 0, 6]
    !![1, 0, -1/2, 1/6; 0, 1, -1/12, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 173/12, 173/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 4, 4, 0, 0, 2, 4, 4, 4, 4, 0, 8, 4, 4, 4, 0, 4, 10, 4, 8, 6, 8, 6, 12, 8, 12, 10, 8, 4, 12, 6, 8, 8, 16, 4, 12, 0, 12, 12, 12, 0, 14, 10, 8, 8, 16, 4, 18, 4, 20, 14, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![14, -5, -1, -5; -5, 14, 5, 1; -1, 5, 16, -5; -5, 1, -5, 16]
    !![16, 5, 1, 5; 5, 16, -5, -1; 1, -5, 14, 5; 5, -1, 5, 14]
    !![1, -5/14, -1/14, -5/14; 0, 1, 65/171, -11/171; 0, 0, 1, -5/14; 0, 0, 0, 1]
    ![14, 171/14, 2422/171, 173/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 4, 4, 2, 4, 2, 4, 4, 4, 0, 4, 0, 2, 2, 8, 10, 2, 0, 12, 4, 8, 4, 4, 4, 16, 4, 8, 8, 8, 4, 14, 4, 10, 14, 12, 10, 14, 4, 10, 4, 12, 8, 12, 12, 8, 8, 12, 8, 12, 8, 20, 8, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![10, 1, -5, -1; 1, 10, 0, -5; -5, 0, 20, 2; -1, -5, 2, 20]
    !![20, -2, 5, 0; -2, 20, -1, 5; 5, -1, 10, -1; 0, 5, -1, 10]
    !![1, 1/10, -1/2, -1/10; 0, 1, 5/99, -49/99; 0, 0, 1, 1/10; 0, 0, 0, 1]
    ![10, 99/10, 1730/99, 173/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 2, 8, 2, 0, 0, 4, 8, 4, 0, 6, 2, 12, 2, 6, 8, 4, 0, 4, 12, 12, 0, 16, 0, 12, 4, 0, 4, 10, 0, 6, 6, 16, 10, 14, 8, 10, 12, 16, 12, 20, 8, 4, 4, 16, 12, 28, 20, 20, 12, 4]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -3, -1; 0, 12, -5, 6; -3, -5, 18, -2; -1, 6, -2, 32]
    !![32, 2, 6, 1; 2, 18, 5, -3; 6, 5, 12, 0; 1, -3, 0, 6]
    !![1, 0, -1/2, -1/6; 0, 1, -5/12, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 173/12, 173/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 0, 8, 4, 0, 2, 0, 0, 4, 8, 0, 8, 0, 8, 0, 4, 8, 2, 0, 8, 18, 12, 10, 16, 0, 12, 6, 4, 4, 8, 6, 12, 0, 8, 8, 4, 12, 8, 16, 16, 0, 22, 18, 8, 4, 16, 4, 22, 4, 24, 6, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![14, -7, -4, -7; -7, 14, -3, 4; -4, -3, 20, 10; -7, 4, 10, 20]
    !![20, 10, 4, 3; 10, 20, 7, -4; 4, 7, 14, -7; 3, -4, -7, 14]
    !![1, -1/2, -2/7, -1/2; 0, 1, -10/21, 1/21; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![14, 21/2, 346/21, 173/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 6, 0, 0, 12, 0, 0, 6, 6, 0, 0, 0, 0, 0, 12, 18, 0, 0, 12, 0, 6, 6, 6, 0, 24, 0, 12, 6, 0, 0, 12, 0, 12, 18, 12, 24, 18, 0, 12, 0, 12, 12, 12, 12, 0, 0, 18, 12, 6, 12, 18, 6, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 0, -1; 0, 16, 5, -7; 0, 5, 34, -13; -1, -7, -13, 36]
    !![88, 1, 1, 3; 1, 12, -1, 2; 1, -1, 6, 2; 3, 2, 2, 6]
    !![1, 0, 0, -1/2; 0, 1, 5/16, -7/16; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![2, 16, 519/16, 173/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 0, 0, 4, 0, 0, 0, 2, 6, 8, 4, 6, 12, 4, 0, 16, 6, 4, 0, 8, 4, 10, 8, 6, 16, 16, 4, 14, 0, 12, 14, 8, 4, 12, 4, 12, 8, 8, 0, 24, 6, 12, 0, 12, 8, 4, 8, 20, 8, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 1, 0; 2, 18, 7, -5; 1, 7, 18, -7; 0, -5, -7, 32]
    !![46, -5, -1, -1; -5, 12, -4, 1; -1, -4, 12, 2; -1, 1, 2, 6]
    !![1, 1/2, 1/4, 0; 0, 1, 13/34, -5/17; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![4, 17, 519/34, 173/6] ![5, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 0, 2, 6, 2, 2, 4, 4, 2, 2, 2, 2, 8, 4, 4, 8, 0, 0, 14, 4, 4, 2, 6, 4, 12, 8, 12, 14, 14, 6, 10, 2, 10, 12, 14, 0, 18, 4, 12, 6, 10, 4, 16, 14, 10, 2, 10, 8, 10, 6, 26, 6, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g13 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![8, 3, 4, -1; 3, 10, 0, 0; 4, 0, 12, -3; -1, 0, -3, 44]
    !![30, -9, -10, 0; -9, 20, 3, 0; -10, 3, 18, 1; 0, 0, 1, 4]
    !![1, 3/8, 1/2, -1/8; 0, 1, -12/71, 3/71; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![8, 71/8, 692/71, 173/4] ![4, 3, 3, 1]
    [1, 0, 0, 0, 2, 2, 6, 0, 2, 0, 0, 4, 2, 2, 6, 2, 4, 0, 2, 0, 6, 0, 8, 2, 6, 6, 8, 10, 6, 8, 12, 2, 14, 2, 8, 8, 14, 4, 10, 6, 14, 8, 10, 4, 12, 16, 14, 8, 16, 6, 18, 22, 10, 6, 22, 10, 16, 20, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g14 : CountedGram 173 58 :=
  checkedPrimeGram <| checkedGram
    !![6, -2, 3, -1; -2, 14, 3, 2; 3, 3, 20, 0; -1, 2, 0, 22]
    !![34, 6, -6, 1; 6, 14, -3, -1; -6, -3, 10, 0; 1, -1, 0, 8]
    !![1, -1/3, 1/2, -1/6; 0, 1, 3/10, 1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 40/3, 173/10, 173/8] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 0, 2, 2, 0, 4, 2, 6, 2, 2, 4, 8, 0, 2, 0, 10, 6, 8, 4, 4, 4, 10, 10, 12, 4, 10, 0, 4, 2, 4, 8, 16, 8, 8, 4, 8, 12, 8, 8, 8, 10, 10, 8, 18, 12, 12, 12, 10, 12, 22, 8, 14, 10, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 15 → CountedGram 173 58 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13, g14]

private noncomputable def family (i : Fin 14) : SH (Gamma0 173) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 14) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 14) (n : ℕ) (hn : n ≤ 58) :
    coeffLin 173 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 14) (Fin 14) ℤ :=
  !![-4, -2, -2, -4, -4, -4, -4, -4, -4, -4, 0, -4, -4, -4; 2, 0, 0, 0, 0, 4, 4, 0, 0, 0, 0, 4, 2, 0; 2, 0, 2, 2, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0; 0, 0, 2, 0, 4, 0, 0, 0, 4, 0, 2, 0, 2, 4; 0, 0, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 0, -1; 0, 2, 0, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0, 1; 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 1, 0, 0; 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 1, 0, -1; 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, 2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0]

private theorem sturm : (Gamma0 173).index ≤ 6 * 29 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 14, ∀ n : Fin (29 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 14, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 173 2 (family i) = ∑ j : Fin 14,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace173 : StrictTraceDelta 173 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 14 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14]
  let leftInverse : Fin 1 → Fin 14 → Fin 14 → ℤ :=
    ![![![6, 20, 6, 36, -64, -2, -46, 28, 30, 44, -14, 52, -54, 100], ![-378, 636, -220, -372, 398, 126, 528, -26, -468, -402, -224, -590, 84, -928], ![264, -700, 264, 636, -288, -88, -602, 126, 530, 514, 174, 708, -6, 924], ![430, -568, 114, 368, -110, 120, -558, 216, 412, 520, 50, 672, 80, 636], ![292, -554, 213, 409, -218, -71, -448, 46, 433, 377, 135, 582, -21, 785], ![37, -140, 116, 143, -105, -65, -152, 41, 106, 87, 19, 110, -17, 248], ![-322, 612, -243, -510, 301, 81, 599, -28, -425, -439, -144, -605, -25, -811], ![-482, 816, -245, -522, 375, 29, 667, -90, -593, -559, -192, -833, -7, -1055], ![-15, -208, 64, 147, -77, 5, -122, 9, 162, 127, 35, 186, -23, 224], ![184, -282, 105, 235, -172, -35, -252, 16, 209, 217, 71, 278, 3, 407], ![126, -54, -32, -34, -80, -42, -18, -44, -2, -24, 22, -14, -28, 46], ![-38, 84, -38, -70, -16, -40, 28, -72, -32, -68, 36, -66, 26, -54], ![-50, 44, -50, -142, -46, -36, 120, -128, -92, -156, 64, -170, -24, -96], ![-86, 240, -86, -358, 22, -24, 238, -138, -272, -262, -10, -324, -16, -380]]]
  exact fixedTrace_of_degeneracy_scaled (N := 173) (M := 173) (p := 2) (B := 58)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 316)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace173

end Paper60.SectionSeven.Brandt.Eight173
