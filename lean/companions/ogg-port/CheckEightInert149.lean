import CheckEightInertBase

/-! # The common inert prime 2 at level 149

The lattice data at level 149 come from the Brandt module at 149.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight149

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 149) := ⟨by decide⟩

private def g0 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 38, 1; -1, -2, 1, 76]
    !![76, 1, 2, 1; 1, 38, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 149/4, 149/2] ![7, 5, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 4, 4, 0, 0, 0, 2, 4, 6, 8, 4, 4, 12, 0, 8, 10, 4, 12, 4, 4, 0, 12, 6, 8, 12, 4, 10, 4, 12, 4, 20, 8, 16, 4, 20, 4, 8, 4, 12, 14, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 8, 3, 2; 1, 3, 20, 1; 1, 2, 1, 38]
    !![38, 1, -2, -1; 1, 20, -3, -1; -2, -3, 8, 0; -1, -1, 0, 4]
    !![1, 0, 1/4, 1/4; 0, 1, 3/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 149/8, 149/4] ![5, 3, 2, 1]
    [1, 0, 2, 0, 2, 0, 4, 0, 2, 0, 2, 4, 6, 2, 2, 0, 4, 4, 8, 2, 8, 6, 8, 4, 6, 6, 6, 4, 4, 6, 10, 10, 10, 12, 12, 10, 16, 4, 16, 12, 16, 12, 16, 6, 16, 4, 12, 8, 18, 10, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 0, 3; -3, 12, -5, -3; 0, -5, 16, 6; 3, -3, 6, 22]
    !![22, 6, 3, -3; 6, 16, 5, 0; 3, 5, 12, -3; -3, 0, -3, 8]
    !![1, -3/8, 0, 3/8; 0, 1, -40/87, -5/29; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 87/8, 1192/87, 149/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 2, 0, 2, 2, 2, 2, 2, 2, 6, 4, 4, 2, 6, 2, 8, 4, 8, 6, 4, 4, 8, 6, 6, 6, 10, 6, 10, 6, 8, 8, 8, 8, 16, 6, 10, 12, 14, 10, 14, 4, 12, 10, 10, 6, 20, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 0, 3; -1, 10, 3, 0; 0, 3, 16, 2; 3, 0, 2, 20]
    !![20, 2, 0, -3; 2, 16, -3, 0; 0, -3, 10, -1; -3, 0, -1, 8]
    !![1, -1/8, 0, 3/8; 0, 1, 24/79, 3/79; 0, 0, 1, 1/8; 0, 0, 0, 1]
    ![8, 79/8, 1192/79, 149/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 2, 2, 0, 0, 4, 0, 6, 2, 4, 2, 0, 8, 6, 6, 2, 4, 8, 6, 8, 8, 14, 0, 4, 4, 6, 2, 18, 2, 10, 6, 12, 6, 12, 4, 10, 10, 12, 2, 12, 10, 18, 20, 20, 6, 24, 18, 6]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![10, -1, 3, 1; -1, 10, -1, -3; 3, -1, 16, -1; 1, -3, -1, 16]
    !![16, 1, -3, -1; 1, 16, 1, 3; -3, 1, 10, 1; -1, 3, 1, 10]
    !![1, -1/10, 3/10, 1/10; 0, 1, -7/99, -29/99; 0, 0, 1, -1/10; 0, 0, 0, 1]
    ![10, 99/10, 1490/99, 149/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 4, 2, 4, 2, 4, 0, 4, 10, 8, 2, 2, 4, 8, 0, 6, 8, 12, 0, 8, 8, 8, 0, 18, 4, 8, 4, 14, 8, 10, 8, 8, 4, 12, 4, 20, 10, 14, 26, 16, 8, 28, 12, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![12, -3, 3, -1; -3, 12, -1, 3; 3, -1, 14, 3; -1, 3, 3, 14]
    !![14, 3, -3, 1; 3, 14, 1, -3; -3, 1, 12, -3; 1, -3, -3, 12]
    !![1, -1/4, 1/4, -1/12; 0, 1, -1/45, 11/45; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![12, 45/4, 596/45, 149/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 4, 0, 2, 4, 2, 4, 4, 8, 2, 4, 2, 10, 0, 4, 8, 2, 0, 8, 8, 8, 4, 12, 8, 10, 4, 16, 8, 2, 12, 22, 8, 4, 12, 16, 8, 16, 10, 10, 6, 8, 12, 16, 0, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 3, -1; 0, 12, -5, -6; 3, -5, 16, 2; -1, -6, 2, 28]
    !![28, -2, -6, 1; -2, 16, 5, 3; -6, 5, 12, 0; 1, 3, 0, 6]
    !![1, 0, 1/2, -1/6; 0, 1, -5/12, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 149/12, 149/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 4, 8, 0, 0, 2, 0, 8, 4, 4, 0, 8, 8, 4, 0, 4, 0, 14, 10, 12, 18, 16, 6, 4, 4, 8, 6, 4, 4, 12, 8, 8, 0, 24, 8, 20, 0, 12, 18, 8, 8, 18, 4, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![10, 5, -5, -1; 5, 14, -5, 4; -5, -5, 16, 6; -1, 4, 6, 20]
    !![20, -6, 4, 1; -6, 16, 5, -5; 4, 5, 14, -5; 1, -5, -5, 10]
    !![1, 1/2, -1/2, -1/10; 0, 1, -5/23, 9/23; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 23/2, 298/23, 149/10] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 2, 0, 4, 4, 0, 6, 0, 4, 4, 4, 6, 4, 4, 4, 0, 6, 8, 4, 6, 12, 0, 8, 2, 12, 4, 22, 0, 16, 6, 4, 8, 16, 10, 8, 12, 10, 0, 12, 12, 8, 18, 14, 8, 20, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -3, 1; 0, 12, -1, -6; -3, -1, 14, 0; 1, -6, 0, 28]
    !![28, 0, 6, -1; 0, 14, 1, 3; 6, 1, 12, 0; -1, 3, 0, 6]
    !![1, 0, -1/2, 1/6; 0, 1, -1/12, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 149/12, 149/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 4, 0, 4, 0, 0, 6, 4, 8, 0, 4, 0, 12, 0, 8, 8, 4, 0, 6, 10, 8, 6, 16, 10, 8, 4, 12, 10, 4, 8, 20, 8, 8, 12, 12, 8, 16, 4, 8, 6, 0, 8, 18, 0, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![10, 5, 1, 0; 5, 10, 1, -1; 1, 1, 20, -10; 0, -1, -10, 20]
    !![20, -10, -1, -1; -10, 20, 0, 1; -1, 0, 10, 5; -1, 1, 5, 10]
    !![1, 1/2, 1/10, 0; 0, 1, 1/15, -2/15; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![10, 15/2, 298/15, 149/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 0, 0, 0, 12, 18, 12, 0, 0, 0, 6, 0, 0, 6, 12, 0, 12, 6, 12, 0, 18, 0, 12, 6, 12, 12, 12, 6, 0, 0, 6, 0, 24, 24, 12, 30, 18, 24, 36, 0, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 0, -1; 0, 16, 1, 5; 0, 1, 28, -9; -1, 5, -9, 30]
    !![76, -1, 1, 3; -1, 10, -1, -2; 1, -1, 6, 2; 3, -2, 2, 6]
    !![1, 0, 0, -1/2; 0, 1, 1/16, 5/16; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![2, 16, 447/16, 149/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 0, 0, 4, 0, 2, 8, 2, 8, 8, 0, 8, 6, 12, 6, 16, 6, 4, 8, 8, 0, 16, 0, 10, 8, 12, 4, 10, 8, 8, 12, 20, 4, 12, 4, 14, 8, 12, 0, 26, 10, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, -1, -1; 0, 14, 5, 4; -1, 5, 18, 7; -1, 4, 7, 28]
    !![38, -1, 2, 1; -1, 12, -3, -1; 2, -3, 10, -2; 1, -1, -2, 6]
    !![1, 0, -1/4, -1/4; 0, 1, 5/14, 2/7; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![4, 14, 447/28, 149/6] ![5, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 2, 2, 6, 2, 2, 4, 0, 4, 8, 2, 6, 8, 2, 4, 4, 4, 2, 16, 6, 8, 6, 10, 2, 16, 4, 14, 6, 10, 6, 12, 14, 4, 8, 22, 0, 18, 2, 14, 8, 14, 6, 20, 6, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 149 50 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, -1, 3; -3, 10, 4, 2; -1, 4, 10, 3; 3, 2, 3, 40]
    !![22, 7, 0, -2; 7, 20, -7, -1; 0, -7, 18, -1; -2, -1, -1, 4]
    !![1, -3/8, -1/8, 3/8; 0, 1, 29/71, 25/71; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![8, 71/8, 596/71, 149/4] ![3, 3, 3, 1]
    [1, 0, 0, 0, 2, 4, 4, 0, 4, 0, 2, 0, 4, 0, 4, 2, 4, 4, 4, 2, 8, 4, 12, 6, 6, 2, 10, 10, 4, 2, 14, 10, 12, 12, 8, 6, 12, 0, 20, 8, 14, 12, 16, 16, 12, 16, 12, 4, 24, 10, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 13 → CountedGram 149 50 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]

private noncomputable def family (i : Fin 12) : SH (Gamma0 149) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 12) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 12) (n : ℕ) (hn : n ≤ 50) :
    coeffLin 149 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-4, -2, -2, -4, -4, -4, -4, -4, -4, 0, -4, -4; 2, 0, 0, 0, 0, 4, 4, 0, 0, 0, 4, 2; 2, 0, 2, 4, 0, 0, 0, 0, 0, 0, 0, 4; 0, 0, 2, 0, 2, 0, 0, 0, 0, 2, 0, 1; 0, 0, 0, 2, 0, 0, 0, 4, 0, 0, 0, 1; 0, 2, 0, 0, 0, 0, 0, 2, 0, 0, -1, 0; 0, 2, 0, 0, 0, 0, 0, 0, 6, 0, -1, 0; 0, 0, 0, 0, 4, 2, 0, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 1, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, -2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, -2]

private theorem sturm : (Gamma0 149).index ≤ 6 * 25 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 12, ∀ n : Fin (25 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 12, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 149 2 (family i) = ∑ j : Fin 12,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace149 : StrictTraceDelta 149 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 12 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let leftInverse : Fin 1 → Fin 12 → Fin 12 → ℤ :=
    ![![![42, 32, -8, -140, -104, -32, -58, 14, -132, -96, 24, -60], ![-176, -236, -48, 230, 18, -192, 294, 84, -150, -362, 358, -360], ![-56, 100, 82, 44, -4, 114, -208, -90, 176, 342, -246, 294], ![72, -98, -29, -133, 51, -9, -23, 24, 3, -27, 87, 50], ![70, -18, -49, -55, 5, 125, -61, -48, 101, 161, -67, 114], ![-73, -76, 19, -42, -74, -31, 4, 47, -61, -93, 50, -125], ![86, -16, 4, -37, -55, -91, 136, 100, -148, -166, 95, -184], ![-23, 64, 91, -66, 6, 43, -116, -79, 57, 129, -166, 201], ![-42, -32, 8, 33, -3, -75, 58, -14, -82, -118, 83, -154], ![166, -6, -52, -54, -34, 6, -56, -16, -2, 18, -58, 38], ![-90, 176, -44, 86, 70, 38, 2, -30, 130, 114, -82, 98], ![-24, 104, -26, 80, 90, 110, -28, -8, 106, 116, -136, 126]]]
  exact fixedTrace_of_degeneracy_scaled (N := 149) (M := 149) (p := 2) (B := 50)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 428)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace149

end Paper60.SectionSeven.Brandt.Eight149
