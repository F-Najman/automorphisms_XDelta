import CheckEightInertBase

/-! # The common inert prime 2 at level 113

The lattice data at level 113 come from the Brandt module at 113.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight113

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 113) := ⟨by decide⟩

private def g0 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 1, 1; 1, 2, 0, 1; 1, 0, 76, 38; 1, 1, 38, 76]
    !![76, -38, -1, 0; -38, 76, 1, -1; -1, 1, 2, -1; 0, -1, -1, 2]
    !![1, 1/2, 1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 3/2, 226/3, 113/2] ![7, 7, 1, 1]
    [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 0, 0, 6, 0, 0, 12, 0, 12, 0, 0, 0, 6, 0, 6, 12, 0, 0, 12, 0, 0, 0, 0, 6, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 0, -1; 2, 4, 1, -1; 0, 1, 38, -19; -1, -1, -19, 38]
    !![38, -19, 1, 1; -19, 38, -1, 0; 1, -1, 4, 2; 1, 0, 2, 4]
    !![1, 1/2, 0, -1/4; 0, 1, 1/3, -1/6; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 3, 113/3, 113/4] ![5, 5, 1, 1]
    [1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 6, 6, 12, 12, 12, 6, 18, 12, 24, 18, 0, 12, 12, 12, 18, 0, 24, 12, 12, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![8, 4, 3, 2; 4, 8, 1, 3; 3, 1, 20, 10; 2, 3, 10, 20]
    !![20, -10, -3, 1; -10, 20, 2, -3; -3, 2, 8, -4; 1, -3, -4, 8]
    !![1, 1/2, 3/8, 1/4; 0, 1, -1/12, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![8, 6, 113/6, 113/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 6, 0, 0, 0, 0, 0, 6, 6, 12, 6, 0, 6, 12, 12, 6, 0, 6, 6, 6, 6, 6, 0, 6, 6, 18, 6, 24, 12, 6, 18, 0, 12, 18, 6, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![10, -5, 3, 1; -5, 10, -1, 2; 3, -1, 16, 8; 1, 2, 8, 16]
    !![16, 8, -2, -1; 8, 16, 1, -3; -2, 1, 10, -5; -1, -3, -5, 10]
    !![1, -1/2, 3/10, 1/10; 0, 1, 1/15, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 15/2, 226/15, 113/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 6, 0, 0, 6, 0, 6, 6, 6, 0, 6, 12, 6, 0, 6, 6, 6, 0, 12, 0, 24, 6, 6, 6, 12, 0, 18, 6, 12, 18, 18, 24, 24, 6, 6]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![16, 8, -1, -6; 8, 16, 5, -1; -1, 5, 12, 6; -6, -1, 6, 12]
    !![12, -6, 1, 5; -6, 12, -6, 1; 1, -6, 16, -8; 5, 1, -8, 16]
    !![1, 1/2, -1/16, -3/8; 0, 1, 11/24, 1/6; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![16, 12, 113/12, 113/16] ![2, 2, 3, 3]
    [1, 0, 0, 0, 0, 0, 6, 0, 12, 6, 0, 0, 0, 6, 0, 12, 0, 0, 6, 18, 12, 0, 12, 6, 18, 0, 18, 6, 12, 0, 12, 0, 12, 12, 24, 0, 18, 24, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![6, 3, -2, -2; 3, 6, 0, -2; -2, 0, 26, 13; -2, -2, 13, 26]
    !![26, -13, 2, 0; -13, 26, -2, 2; 2, -2, 6, -3; 0, 2, -3, 6]
    !![1, 1/2, -1/3, -1/3; 0, 1, 2/9, -2/9; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![6, 9/2, 226/9, 113/6] ![4, 4, 2, 2]
    [1, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 6, 6, 12, 0, 12, 0, 18, 0, 12, 24, 0, 0, 12, 12, 6, 6, 12, 12, 12, 0, 12, 0, 12, 0, 18, 0, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![12, 6, -1, -4; 6, 12, 3, -1; -1, 3, 14, 7; -4, -1, 7, 14]
    !![14, -7, 1, 3; -7, 14, -4, 1; 1, -4, 12, -6; 3, 1, -6, 12]
    !![1, 1/2, -1/12, -1/3; 0, 1, 7/18, 1/9; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![12, 9, 113/9, 113/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 6, 6, 0, 6, 6, 0, 6, 0, 6, 0, 6, 6, 12, 0, 12, 6, 6, 12, 6, 12, 6, 12, 12, 12, 12, 6, 24, 6, 6, 6, 24, 6, 6]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 1, 1; 1, 18, -8, -1; 1, -8, 24, -2; 1, -1, -2, 20]
    !![64, -6, -5, -4; -6, 8, 3, 1; -5, 3, 6, 1; -4, 1, 1, 6]
    !![1, 1/2, 1/2, 1/2; 0, 1, -17/35, -3/35; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![2, 35/2, 678/35, 113/6] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 6, 4, 4, 10, 4, 4, 4, 10, 2, 12, 2, 10, 16, 4, 4, 14, 6, 8, 0, 16, 10, 16, 0, 12, 12, 2, 10, 14, 4, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, -2, 0; -1, 8, 4, -3; -2, 4, 12, 1; 0, -3, 1, 30]
    !![20, 1, 3, 0; 1, 18, -6, 2; 3, -6, 12, -1; 0, 2, -1, 4]
    !![1, -1/6, -1/3, 0; 0, 1, 22/47, -18/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 452/47, 113/4] ![3, 3, 2, 1]
    [1, 0, 0, 2, 2, 0, 6, 2, 4, 0, 2, 2, 2, 0, 10, 2, 6, 8, 8, 2, 14, 6, 8, 4, 8, 12, 14, 18, 6, 6, 16, 10, 14, 6, 12, 4, 24, 14, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 113 38 :=
  checkedPrimeGram <| checkedGram
    !![8, 3, 0, -1; 3, 10, -2, -3; 0, -2, 10, -1; -1, -3, -1, 20]
    !![16, -5, -1, 0; -5, 14, 3, 2; -1, 3, 12, 1; 0, 2, 1, 6]
    !![1, 3/8, 0, -1/8; 0, 1, -16/71, -21/71; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![8, 71/8, 678/71, 113/6] ![3, 3, 2, 2]
    [1, 0, 0, 0, 2, 4, 2, 0, 2, 6, 2, 0, 6, 4, 6, 6, 6, 2, 10, 8, 8, 10, 10, 4, 18, 2, 10, 4, 10, 4, 18, 6, 18, 14, 10, 6, 16, 2, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 10 → CountedGram 113 38 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]

private noncomputable def family (i : Fin 9) : SH (Gamma0 113) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 9) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 9) (n : ℕ) (hn : n ≤ 38) :
    coeffLin 113 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-9, -6, -9, -9, -9, -9, -6, -8, -8; 6, 0, 3, 6, 0, 0, 1, 4, 3; 0, 3, 3, 0, 0, 3, 2, 3, 3; 0, 3, 0, 0, 3, 0, 2, 2, 2; 0, 0, 0, 3, 0, 3, 1, 3, 2; 0, 0, 3, 0, 6, 3, 3, 4, 4; 0, 0, 0, 0, 0, 0, 0, -3, 0; 0, 0, 0, 0, 0, 0, -3, -3, -3; 0, 0, 0, 0, 0, 0, 0, -3, -3]

private theorem sturm : (Gamma0 113).index ≤ 6 * 19 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 9, ∀ n : Fin (19 + 1),
    ((3 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 9, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 113 2 (family i) = ∑ j : Fin 9,
      ((A j i : ℂ) / ((3 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace113 : StrictTraceDelta 113 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 9 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9]
  let leftInverse : Fin 1 → Fin 9 → Fin 9 → ℤ :=
    ![![![0, 68, 0, 0, 0, 0, 0, 0, 0], ![-107, 14, -20, 47, -36, -50, 30, 15, -1], ![-4, -16, -16, -44, 12, -40, 24, 12, -28], ![-36, -8, -8, 12, -28, -20, 12, 40, 20], ![-57, 10, 44, -15, -16, -26, 2, 1, 9], ![-77, -2, -36, -31, -24, -22, 54, -7, 5], ![144, -36, -36, -48, -24, 12, -48, -24, -12], ![111, -66, 36, -3, 24, 90, -54, -27, -39], ![6, 24, 24, 66, 84, 60, -36, -18, 42]]]
  exact fixedTrace_of_degeneracy_scaled (N := 113) (M := 113) (p := 2) (B := 38)
    (by decide) (by decide) family q coeff_family A (d := 3) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 408)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace113

end Paper60.SectionSeven.Brandt.Eight113
