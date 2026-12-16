import CheckEightInertBase

/-! # The common inert prime 3 at level 151

The lattice data at level 151 come from the Brandt module at 151.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight151

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 151) := ⟨by decide⟩

private def g0 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 76, 0; 0, 1, 0, 76]
    !![76, 0, -1, 0; 0, 76, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 151/2, 151/2] ![8, 8, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0, 4, 0, 8, 0, 4, 8, 8, 16, 16, 24, 16, 0, 24, 24, 0, 16, 16, 20, 20, 16, 8, 24, 32, 0, 16, 0, 16, 32, 16, 8, 16, 16, 4, 32, 16, 16, 16, 32, 0, 0, 20, 8, 40, 16, 32, 16, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, -1, 0; 0, 4, 0, -1; -1, 0, 38, 0; 0, -1, 0, 38]
    !![38, 0, 1, 0; 0, 38, 0, 1; 1, 0, 4, 0; 0, 1, 0, 4]
    !![1, 0, -1/4, 0; 0, 1, 0, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 151/4, 151/4] ![6, 6, 2, 2]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 4, 0, 4, 4, 12, 8, 12, 0, 8, 4, 8, 16, 8, 4, 8, 8, 4, 8, 12, 0, 12, 16, 12, 8, 24, 8, 24, 8, 12, 8, 0, 20, 16, 16, 16, 16, 24, 8, 24, 12, 8, 16, 20, 16, 8, 8, 8, 16, 8, 16, 24, 8, 12, 24, 8, 0, 36, 8, 28, 16, 24, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 0; 0, 8, 0, 3; 3, 0, 20, 0; 0, 3, 0, 20]
    !![20, 0, -3, 0; 0, 20, 0, -3; -3, 0, 8, 0; 0, -3, 0, 8]
    !![1, 0, 3/8, 0; 0, 1, 0, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 151/8, 151/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 4, 4, 0, 0, 8, 8, 4, 4, 0, 0, 16, 16, 4, 0, 8, 0, 8, 16, 8, 0, 8, 8, 8, 8, 4, 0, 20, 12, 4, 0, 16, 8, 16, 8, 12, 0, 8, 16, 32, 16, 12, 8, 16, 16, 32, 20, 16, 16, 12, 8, 24, 16, 12, 0, 16, 8, 24, 8, 28, 16, 16, 8, 36, 16, 28, 32, 20, 8, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 3, 0; 0, 10, 0, 3; 3, 0, 16, 0; 0, 3, 0, 16]
    !![16, 0, -3, 0; 0, 16, 0, -3; -3, 0, 10, 0; 0, -3, 0, 10]
    !![1, 0, 3/10, 0; 0, 1, 0, 3/10; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 151/10, 151/10] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 4, 0, 0, 4, 0, 8, 0, 0, 8, 0, 8, 8, 0, 8, 0, 8, 8, 4, 0, 8, 8, 8, 8, 8, 0, 16, 4, 16, 0, 4, 0, 16, 8, 8, 16, 16, 8, 24, 4, 16, 12, 0, 8, 24, 8, 24, 16, 16, 24, 24, 8, 16, 0, 0, 12, 16, 8, 16, 16, 24, 24, 16, 24, 8, 16, 8, 8, 28, 8, 28, 24, 28, 24, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 4; 0, 8, 4, 3; 3, 4, 22, 3; 4, 3, 3, 22]
    !![22, 3, -3, -4; 3, 22, -4, -3; -3, -4, 8, 0; -4, -3, 0, 8]
    !![1, 0, 3/8, 1/2; 0, 1, 1/2, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 151/8, 151/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 8, 8, 0, 0, 0, 4, 0, 8, 12, 16, 8, 8, 0, 8, 4, 8, 8, 0, 12, 0, 0, 4, 16, 0, 8, 20, 8, 20, 0, 20, 8, 24, 0, 12, 8, 8, 4, 16, 8, 12, 16, 16, 0, 24, 28, 16, 24, 20, 8, 32, 24, 16, 16, 20, 0, 24, 8, 20, 16, 24, 8, 28, 0, 16, 16, 28, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![14, -6, 3, 0; -6, 14, 0, -3; 3, 0, 14, -6; 0, -3, -6, 14]
    !![14, 6, -3, 0; 6, 14, 0, 3; -3, 0, 14, 6; 0, 3, 6, 14]
    !![1, -3/7, 3/14, 0; 0, 1, 9/80, -21/80; 0, 0, 1, -3/7; 0, 0, 0, 1]
    ![14, 80/7, 1057/80, 151/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 8, 4, 0, 0, 4, 8, 0, 8, 0, 4, 4, 8, 0, 4, 0, 4, 8, 16, 0, 0, 8, 16, 8, 16, 0, 4, 16, 20, 16, 8, 4, 0, 8, 16, 8, 16, 0, 4, 16, 16, 8, 16, 8, 8, 8, 16, 8, 16, 20, 24, 16, 8, 0, 40, 24, 24, 24, 24, 8, 24, 0, 28, 8, 32, 16, 28, 8, 20, 8, 4, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, -1, -4; 0, 12, 4, -1; -1, 4, 14, 0; -4, -1, 0, 14]
    !![14, 0, 1, 4; 0, 14, -4, 1; 1, -4, 12, 0; 4, 1, 0, 12]
    !![1, 0, -1/12, -1/3; 0, 1, 1/3, -1/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 151/12, 151/12] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 4, 4, 0, 4, 0, 0, 8, 0, 12, 4, 4, 8, 4, 0, 0, 0, 4, 8, 12, 4, 4, 0, 16, 4, 16, 8, 12, 8, 16, 16, 12, 4, 0, 12, 8, 4, 4, 12, 12, 20, 24, 8, 20, 12, 8, 4, 12, 4, 16, 8, 24, 16, 16, 4, 40, 8, 16, 16, 20, 8, 28, 0, 32, 8, 36, 20, 32, 20, 12, 20, 8, 12, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, -5, 4; 0, 12, -4, -5; -5, -4, 16, 0; 4, -5, 0, 16]
    !![16, 0, 5, -4; 0, 16, 4, 5; 5, 4, 12, 0; -4, 5, 0, 12]
    !![1, 0, -5/12, 1/3; 0, 1, -1/3, -5/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 151/12, 151/12] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 0, 4, 0, 4, 4, 4, 4, 4, 4, 0, 0, 4, 0, 8, 8, 4, 8, 8, 4, 12, 4, 4, 4, 4, 8, 12, 4, 12, 8, 4, 12, 16, 0, 20, 8, 20, 8, 12, 8, 12, 12, 8, 4, 16, 8, 24, 8, 24, 4, 16, 12, 16, 12, 16, 8, 24, 8, 12, 20, 24, 16, 28, 16, 12, 20, 20, 12, 32, 8, 20, 12, 28, 16, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 1, -2; 0, 6, 2, 1; 1, 2, 26, 0; -2, 1, 0, 26]
    !![26, 0, -1, 2; 0, 26, -2, -1; -1, -2, 6, 0; 2, -1, 0, 6]
    !![1, 0, 1/6, -1/3; 0, 1, 1/3, 1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 151/6, 151/6] ![5, 5, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 4, 4, 12, 4, 4, 8, 0, 4, 4, 4, 8, 8, 4, 8, 8, 16, 4, 16, 8, 12, 4, 12, 4, 20, 4, 8, 12, 8, 0, 12, 8, 16, 4, 20, 0, 24, 0, 12, 16, 8, 12, 12, 4, 28, 16, 16, 12, 20, 4, 20, 8, 28, 20, 20, 20, 24, 12, 32, 12, 32, 24, 8, 36, 28, 24, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 2, -5; 0, 10, -5, 2; 2, -5, 18, -2; -5, 2, -2, 18]
    !![18, -2, -2, 5; -2, 18, 5, -2; -2, 5, 10, 0; 5, -2, 0, 10]
    !![1, 0, 1/5, -1/2; 0, 1, -1/2, 1/5; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 151/10, 151/10] ![4, 4, 3, 3]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 8, 4, 0, 8, 0, 0, 0, 12, 0, 8, 8, 8, 0, 8, 0, 8, 16, 16, 0, 0, 0, 8, 4, 16, 8, 0, 8, 8, 8, 16, 8, 8, 8, 24, 12, 20, 28, 8, 8, 16, 8, 16, 16, 16, 0, 16, 8, 16, 0, 16, 12, 40, 0, 12, 40, 16, 8, 16, 8, 12, 16, 24, 16, 32, 0, 8, 8, 32, 16, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 1, 0; -1, 16, 0, 4; 1, 0, 20, 5; 0, 4, 5, 40]
    !![80, 5, -4, 0; 5, 10, 0, -1; -4, 0, 8, -1; 0, -1, -1, 4]
    !![1, -1/2, 1/2, 0; 0, 1, 1/31, 8/31; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 31/2, 604/31, 151/4] ![9, 3, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 4, 2, 8, 0, 4, 0, 4, 0, 6, 2, 6, 4, 6, 8, 8, 0, 8, 6, 8, 8, 4, 6, 12, 6, 8, 8, 8, 8, 12, 12, 14, 6, 20, 4, 16, 10, 16, 16, 8, 18, 20, 8, 12, 8, 24, 8, 28, 16, 16, 4, 8, 10, 20, 8, 12, 20, 10, 16, 24, 12, 14, 22, 12, 0, 30, 8, 22, 20, 12, 16, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 0, 2; -1, 12, 5, 2; 0, 5, 18, -7; 2, 2, -7, 20]
    !![20, 3, -2, -3; 3, 16, -6, -4; -2, -6, 12, 5; -3, -4, 5, 10]
    !![1, -1/8, 0, 1/4; 0, 1, 8/19, 18/95; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![8, 95/8, 302/19, 151/10] ![4, 4, 3, 3]
    [1, 0, 0, 0, 2, 0, 2, 0, 0, 4, 4, 4, 6, 6, 4, 4, 4, 0, 6, 0, 4, 6, 6, 6, 10, 10, 6, 2, 6, 4, 14, 2, 18, 4, 6, 10, 14, 2, 16, 8, 18, 8, 14, 14, 10, 14, 12, 2, 20, 10, 12, 12, 12, 10, 24, 10, 20, 14, 10, 16, 24, 8, 14, 14, 20, 8, 26, 4, 20, 12, 22, 18, 34, 16, 18, 22, 26, 12, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 151 78 :=
  checkedPrimeGram <| checkedGram
    !![4, -1, 1, 2; -1, 10, 2, -1; 1, 2, 24, 12; 2, -1, 12, 32]
    !![40, 4, -1, -2; 4, 16, -2, 1; -1, -2, 8, -3; -2, 1, -3, 6]
    !![1, -1/4, 1/4, 1/2; 0, 1, 3/13, -2/39; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 39/4, 302/13, 151/6] ![6, 4, 2, 2]
    [1, 0, 2, 0, 0, 2, 2, 0, 4, 0, 0, 2, 2, 2, 0, 8, 6, 2, 6, 8, 16, 8, 6, 2, 10, 0, 10, 14, 10, 0, 6, 6, 6, 8, 2, 2, 20, 10, 4, 8, 14, 8, 20, 2, 18, 6, 8, 4, 20, 8, 26, 20, 16, 6, 16, 10, 16, 18, 20, 6, 24, 16, 12, 14, 26, 16, 18, 24, 22, 16, 22, 10, 28, 4, 22, 18, 34, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 13 → CountedGram 151 78 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]

private noncomputable def family (i : Fin 12) : SH (Gamma0 151) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 12) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 12) (n : ℕ) (hn : n ≤ 78) :
    coeffLin 151 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 12) (Fin 12) ℤ :=
  !![0, 0, 0, 0, 0, 2, 2, 0, 0, 1, 2, 0; 0, 0, 0, 0, 4, 0, 0, 0, 4, 2, -1, 1; 0, 0, 4, 0, 0, 2, 0, 0, 0, -1, 3, 1; 0, 0, 0, 4, 0, 2, 0, 0, 0, -1, 3, 1; 0, 4, 0, 0, 0, 0, 2, 0, 0, 3, 0, 0; 4, 0, 4, 4, 0, 0, 0, 2, 0, -2, 3, 4; 4, 0, 0, 0, 4, 0, 2, 2, 0, 2, 0, 3; -8, -8, -8, -8, -8, -6, -6, -8, -4, -4, -6, -8; 0, 4, 0, 0, 0, 0, 0, 2, 0, 2, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2; 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, 0]

private theorem sturm : (Gamma0 151).index ≤ 6 * 26 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 12, ∀ n : Fin (26 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 12, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 151 3 (family i) = ∑ j : Fin 12,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace151 : StrictTraceDelta 151 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 12 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let leftInverse : Fin 1 → Fin 12 → Fin 12 → ℤ :=
    ![![![-202, 154, 62, 66, -22, 18, 14, 46, 4, 50, -38, 44], ![-30, -176, 14, 132, -44, -74, 50, 26, 118, -98, -32, -154], ![-170, -110, -82, 22, 154, 105, 1, -14, -138, 90, -20, 55], ![-134, -44, -2, 154, 110, 97, -59, 100, -86, 14, -30, 143], ![58, 66, 102, -110, -44, -107, 105, -18, 30, 12, 78, -33], ![-116, -132, -204, 220, 88, 214, 32, 36, -60, -24, -156, 66], ![-110, 0, 132, 0, 0, 132, 22, 176, 110, 44, 44, 0], ![0, 0, 242, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-132, 0, 110, 0, 0, -132, -22, 66, 132, -44, -44, 0], ![284, -44, -68, -88, -132, -90, -70, 12, -20, -8, -52, 22], ![248, 132, -148, -220, -88, -82, -10, -344, -72, 68, 200, -66], ![204, 132, -192, -220, -88, -126, -98, -80, -28, -108, 24, -66]]]
  exact fixedTrace_of_degeneracy_scaled (N := 151) (M := 151) (p := 3) (B := 78)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 968)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace151

end Paper60.SectionSeven.Brandt.Eight151
