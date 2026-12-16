import CheckEightInertBase

/-! # The common inert prime 2 at level 163

The lattice data at level 163 come from the Brandt module at 163.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight163

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 163) := ⟨by decide⟩

private def g0 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 82, 0; 0, 1, 0, 82]
    !![82, 0, -1, 0; 0, 82, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 163/2, 163/2] ![7, 7, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0, 4, 0, 8, 0, 4, 8, 0, 0, 8, 16, 16, 8, 16, 24, 0, 24, 16, 4, 28, 16, 24, 16, 16, 0, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 42, 1; 2, 1, 1, 42]
    !![42, 1, -1, -2; 1, 42, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 163/4, 163/4] ![5, 5, 1, 1]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 4, 0, 4, 0, 8, 8, 8, 0, 8, 8, 16, 8, 8, 0, 0, 16, 4, 8, 16, 8, 20, 0, 0, 8, 16, 4, 16, 12, 8, 16, 16, 12, 24, 8, 20, 16, 16, 12, 16, 8, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -3, -2; 0, 8, 2, -3; -3, 2, 22, 0; -2, -3, 0, 22]
    !![22, 0, 3, 2; 0, 22, -2, 3; 3, -2, 8, 0; 2, 3, 0, 8]
    !![1, 0, -3/8, -1/4; 0, 1, 1/4, -3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 163/8, 163/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 0, 0, 4, 4, 4, 4, 0, 4, 4, 8, 0, 12, 8, 4, 8, 12, 4, 4, 8, 4, 0, 4, 12, 8, 12, 4, 8, 12, 0, 8, 8, 16, 8, 16, 4, 12, 8, 8, 0, 20, 4, 12, 12, 24, 12, 20, 20, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![14, -6, 0, 5; -6, 16, 5, 0; 0, 5, 14, 6; 5, 0, 6, 16]
    !![16, 6, 0, -5; 6, 14, -5, 0; 0, -5, 16, -6; -5, 0, -6, 14]
    !![1, -3/7, 0, 5/14; 0, 1, 35/94, 15/94; 0, 0, 1, 3/7; 0, 0, 0, 1]
    ![14, 94/7, 1141/94, 163/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 0, 4, 0, 4, 0, 4, 0, 8, 8, 8, 4, 12, 0, 8, 8, 8, 4, 8, 8, 4, 12, 8, 12, 16, 4, 4, 4, 20, 4, 16, 4, 8, 12, 12, 4, 16, 8, 16, 8, 12, 16, 20, 16, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, -1, 4; 0, 10, -4, -1; -1, -4, 18, 0; 4, -1, 0, 18]
    !![18, 0, 1, -4; 0, 18, 4, 1; 1, 4, 10, 0; -4, 1, 0, 10]
    !![1, 0, -1/10, 2/5; 0, 1, -2/5, -1/10; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 163/10, 163/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 4, 8, 0, 0, 4, 4, 4, 4, 0, 12, 0, 12, 4, 4, 0, 4, 12, 8, 8, 12, 0, 8, 4, 12, 4, 0, 0, 20, 4, 0, 8, 16, 8, 16, 20, 16, 12, 4, 8, 20, 8, 24, 12, 16, 4, 24, 4, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, 5, -2; 0, 12, 2, 5; 5, 2, 16, 0; -2, 5, 0, 16]
    !![16, 0, -5, 2; 0, 16, -2, -5; -5, -2, 12, 0; 2, -5, 0, 12]
    !![1, 0, 5/12, -1/6; 0, 1, 1/6, 5/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 163/12, 163/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 0, 4, 4, 0, 0, 8, 4, 0, 4, 8, 4, 4, 8, 0, 0, 4, 4, 8, 4, 8, 4, 8, 12, 16, 0, 8, 4, 12, 8, 8, 8, 16, 8, 12, 4, 12, 0, 12, 16, 16, 20, 16, 4, 12, 8, 8, 4, 16, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, 1, 2; 0, 12, -2, 1; 1, -2, 14, 0; 2, 1, 0, 14]
    !![14, 0, -1, -2; 0, 14, 2, -1; -1, 2, 12, 0; -2, -1, 0, 12]
    !![1, 0, 1/12, 1/6; 0, 1, -1/6, 1/12; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 163/12, 163/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 8, 0, 8, 4, 4, 4, 4, 4, 4, 4, 8, 4, 8, 0, 0, 4, 8, 4, 16, 0, 12, 8, 8, 12, 12, 16, 12, 8, 12, 12, 16, 4, 12, 8, 12, 0, 16, 16, 4, 8, 12, 8, 16, 16, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -1, 2; 0, 6, -2, -1; -1, -2, 28, 0; 2, -1, 0, 28]
    !![28, 0, 1, -2; 0, 28, 2, 1; 1, 2, 6, 0; -2, 1, 0, 6]
    !![1, 0, -1/6, 1/3; 0, 1, -1/3, -1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 163/6, 163/6] ![4, 4, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 4, 0, 4, 12, 4, 4, 4, 8, 0, 4, 4, 4, 12, 4, 4, 4, 12, 8, 20, 0, 16, 4, 12, 4, 12, 4, 20, 16, 4, 0, 8, 4, 16, 8, 12, 4, 20, 12, 8, 12, 12, 0, 12, 4, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 1, 0; -1, 24, 10, -10; 1, 10, 26, -1; 0, -10, -1, 32]
    !![88, 7, -6, 2; 7, 10, -4, 3; -6, -4, 8, -1; 2, 3, -1, 6]
    !![1, -1/2, 1/2, 0; 0, 1, 21/47, -20/47; 0, 0, 1, 1/6; 0, 0, 0, 1]
    ![2, 47/2, 978/47, 163/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 0, 4, 4, 6, 8, 4, 4, 12, 4, 8, 2, 4, 4, 8, 14, 0, 0, 4, 0, 20, 0, 12, 4, 4, 2, 14, 4, 12, 14, 14, 12, 16, 10, 20, 4, 4, 6, 24, 6, 16, 14, 16, 0, 10, 16, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 14, -2, 3; 1, -2, 18, -6; 1, 3, -6, 30]
    !![42, 0, -3, -2; 0, 12, 1, -1; -3, 1, 10, 2; -2, -1, 2, 6]
    !![1, 0, 1/4, 1/4; 0, 1, -1/7, 3/14; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![4, 14, 489/28, 163/6] ![5, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 2, 2, 6, 2, 0, 2, 0, 2, 10, 2, 2, 10, 6, 4, 4, 6, 0, 10, 10, 6, 0, 10, 4, 18, 2, 8, 4, 8, 4, 16, 4, 12, 14, 14, 4, 10, 10, 14, 4, 10, 14, 26, 4, 24, 12, 10, 4, 8, 4, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 2, -1; -1, 14, 6, 2; 2, 6, 18, 5; -1, 2, 5, 18]
    !![22, 3, -4, 2; 3, 14, -5, 0; -4, -5, 12, -3; 2, 0, -3, 10]
    !![1, -1/8, 1/4, -1/8; 0, 1, 50/111, 5/37; 0, 0, 1, 3/10; 0, 0, 0, 1]
    ![8, 111/8, 1630/111, 163/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 0, 4, 4, 4, 4, 2, 6, 2, 6, 2, 6, 0, 6, 4, 4, 6, 10, 8, 4, 4, 6, 2, 14, 2, 6, 8, 6, 10, 18, 6, 10, 8, 20, 6, 20, 6, 14, 6, 4, 4, 18, 10, 10, 10, 14, 10, 20, 14, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, 0, -2; -1, 8, -1, 4; 0, -1, 14, 3; -2, 4, 3, 44]
    !![28, 3, 0, 1; 3, 22, 2, -2; 0, 2, 12, -1; 1, -2, -1, 4]
    !![1, -1/6, 0, -1/3; 0, 1, -6/47, 22/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 652/47, 163/4] ![4, 3, 2, 1]
    [1, 0, 0, 2, 2, 0, 2, 2, 2, 0, 6, 0, 6, 0, 6, 0, 4, 2, 2, 4, 2, 4, 8, 2, 6, 4, 10, 8, 4, 4, 12, 6, 10, 10, 14, 12, 14, 8, 4, 6, 16, 8, 18, 4, 12, 14, 18, 6, 20, 10, 4, 8, 12, 12, 20, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![6, 1, 1, 0; 1, 12, -4, 6; 1, -4, 20, -9; 0, 6, -9, 26]
    !![28, -3, -2, 0; -3, 16, 2, -3; -2, 2, 10, 3; 0, -3, 3, 8]
    !![1, 1/6, 1/6, 0; 0, 1, -25/71, 36/71; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![6, 71/6, 1304/71, 163/8] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 2, 0, 4, 0, 6, 6, 4, 2, 8, 4, 4, 0, 8, 4, 2, 8, 6, 10, 6, 8, 6, 6, 10, 0, 12, 6, 6, 4, 14, 2, 10, 6, 12, 4, 14, 8, 18, 20, 10, 8, 18, 10, 6, 8, 14, 4, 24, 18, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g13 : CountedGram 163 56 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 2, 1; -3, 16, 6, -5; 2, 6, 20, 5; 1, -5, 5, 18]
    !![24, 7, -5, 2; 7, 16, -7, 6; -5, -7, 12, -5; 2, 6, -5, 12]
    !![1, -3/8, 1/4, 1/8; 0, 1, 54/119, -37/119; 0, 0, 1, 5/12; 0, 0, 0, 1]
    ![8, 119/8, 1956/119, 163/12] ![4, 3, 2, 2]
    [1, 0, 0, 0, 2, 0, 0, 0, 2, 4, 2, 6, 8, 0, 6, 2, 4, 2, 6, 6, 0, 4, 6, 2, 8, 2, 4, 4, 6, 6, 18, 6, 8, 8, 8, 16, 12, 10, 10, 8, 20, 4, 18, 0, 6, 2, 12, 6, 22, 12, 6, 8, 16, 12, 16, 6, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 14 → CountedGram 163 56 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13]

private noncomputable def family (i : Fin 13) : SH (Gamma0 163) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 13) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 13) (n : ℕ) (hn : n ≤ 56) :
    coeffLin 163 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 13) (Fin 13) ℤ :=
  !![-4, -2, -4, -4, -4, -4, -4, -2, -4, -4, -4, -3, -3; 4, 0, 2, 0, 2, 0, 0, -1, 1, 2, 3, 1, 2; 0, 2, 0, 2, 0, 2, 0, 2, 0, 2, 1, 2, 2; 0, 0, 2, 4, 0, 0, 0, 0, 1, 2, 1, 2, 1; 0, 2, 0, 0, 2, 0, 2, 1, 1, 0, 1, 3, 2; 0, 0, 2, 0, 0, 2, 2, 1, 0, 2, 3, 1, 2; 0, 0, 0, 0, 2, 2, 2, 1, 1, 0, 2, 2, 2; 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, -2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 2, 0, 2, 0, -2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2, -4, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, 0, -2; 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0, -2, -2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2]

private theorem sturm : (Gamma0 163).index ≤ 6 * 28 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 13, ∀ n : Fin (28 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 13, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 163 2 (family i) = ∑ j : Fin 13,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace163 : StrictTraceDelta 163 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 13 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13]
  let leftInverse : Fin 1 → Fin 13 → Fin 13 → ℤ :=
    ![![![404, 179, -343, -134, -415, 344, -309, 47, -106, 200, 169, -203, -81], ![-898, -111, 77, 370, 426, -318, 211, 124, -132, -314, -130, -4, 89], ![1020, -486, -38, -462, -395, 202, -14, 421, -34, 182, 303, -327, -98], ![-324, -360, -388, -188, 350, -56, -216, -48, -128, 32, -84, -88, -124], ![228, -325, -331, 158, -272, 682, -195, 188, 270, 106, -18, -118, 23], ![-228, 325, -363, -158, 272, 12, 195, -188, -270, -106, 18, 118, -23], ![376, -122, 416, -56, -132, 382, -212, 30, 80, -20, 226, -292, -96], ![1064, -360, -388, -188, -344, -56, -216, -48, -128, 32, -84, -88, -124], ![-1132, 670, 298, 80, 486, -744, 402, -142, 84, -368, -422, 318, 38], ![28, -46, 282, 616, -630, 656, 250, -330, 508, 220, 290, -258, 362], ![-480, -302, 222, 544, 390, -340, 374, 6, 16, -4, -510, 358, -158], ![-272, 546, 334, -432, -126, -424, 50, -66, -176, 44, 58, 226, 350], ![52, 212, 28, -244, 218, -368, -428, -18, -48, 12, 142, 314, -220]]]
  exact fixedTrace_of_degeneracy_scaled (N := 163) (M := 163) (p := 2) (B := 56)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2776)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace163

end Paper60.SectionSeven.Brandt.Eight163
