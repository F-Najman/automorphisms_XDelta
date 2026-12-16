import CheckEightInertBase

/-! # The common inert prime 3 at level 194

The lattice data at level 97 come from the Brandt module at 97.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight194

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 97) := ⟨by decide⟩

private def g0 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 0, 1; 1, 4, -1, 0; 0, -1, 28, 14; 1, 0, 14, 56]
    !![56, -14, 0, -1; -14, 28, 1, 0; 0, 1, 4, -1; -1, 0, -1, 2]
    !![1, 1/2, 0, 1/2; 0, 1, -2/7, -1/7; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 7/2, 194/7, 97/2] ![7, 5, 2, 1]
    [1, 2, 4, 0, 6, 0, 0, 2, 8, 2, 0, 4, 0, 0, 6, 8, 10, 8, 8, 6, 4, 4, 8, 18, 4, 2, 0, 12, 18, 16, 24, 8, 16, 16, 24, 12, 22, 8, 18, 28, 16, 0, 16, 12, 16, 20, 42, 16, 20, 10, 12, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 0, 1; 2, 8, -1, 0; 0, -1, 14, 7; 1, 0, 7, 28]
    !![28, -7, 0, -1; -7, 14, 1, 0; 0, 1, 8, -2; -1, 0, -2, 4]
    !![1, 1/2, 0, 1/4; 0, 1, -1/7, -1/14; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 7, 97/7, 97/4] ![5, 3, 2, 2]
    [1, 0, 2, 0, 4, 0, 0, 2, 6, 4, 4, 0, 4, 0, 10, 8, 12, 8, 10, 6, 8, 8, 8, 6, 12, 8, 0, 12, 18, 12, 20, 12, 18, 16, 20, 8, 24, 8, 14, 20, 16, 4, 20, 8, 16, 20, 30, 8, 24, 12, 22, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![8, -2, -2, -1; -2, 10, -3, -3; -2, -3, 12, 4; -1, -3, 4, 14]
    !![14, 4, 3, 1; 4, 12, 3, 2; 3, 3, 10, -2; 1, 2, -2, 8]
    !![1, -1/4, -1/4, -1/8; 0, 1, -7/19, -13/38; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![8, 19/2, 194/19, 97/8] ![3, 3, 3, 2]
    [1, 0, 0, 0, 2, 2, 2, 4, 6, 4, 4, 2, 6, 0, 8, 6, 10, 6, 12, 4, 10, 8, 4, 6, 14, 10, 4, 14, 16, 6, 20, 8, 18, 10, 18, 12, 24, 8, 14, 14, 22, 14, 26, 10, 18, 18, 14, 10, 32, 14, 26, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![6, 1, 3, -3; 1, 10, 3, 4; 3, 3, 12, -2; -3, 4, -2, 20]
    !![20, -2, -4, 3; -2, 12, -3, -3; -4, -3, 10, 1; 3, -3, 1, 6]
    !![1, 1/6, 1/2, -1/2; 0, 1, 15/59, 27/59; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![6, 59/6, 582/59, 97/6] ![4, 3, 3, 2]
    [1, 0, 0, 2, 0, 2, 4, 2, 2, 4, 6, 2, 8, 4, 6, 6, 8, 4, 10, 4, 12, 10, 10, 2, 18, 8, 14, 8, 12, 6, 16, 10, 16, 10, 10, 12, 22, 8, 14, 8, 24, 16, 26, 12, 24, 20, 12, 14, 36, 14, 26, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![6, 2, 3, -2; 2, 10, 0, -5; 3, 0, 12, -4; -2, -5, -4, 20]
    !![20, -4, -5, 0; -4, 12, 2, 3; -5, 2, 10, 2; 0, 3, 2, 6]
    !![1, 1/3, 1/2, -1/3; 0, 1, -3/28, -13/28; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![6, 28/3, 291/28, 97/6] ![4, 3, 3, 2]
    [1, 0, 0, 2, 0, 2, 6, 0, 0, 2, 6, 6, 12, 10, 2, 4, 2, 0, 8, 6, 14, 8, 14, 4, 20, 8, 24, 6, 10, 4, 14, 4, 12, 12, 4, 14, 22, 14, 16, 10, 28, 10, 26, 12, 26, 20, 10, 12, 34, 18, 24, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 1, -1; -1, 12, 5, -1; 1, 5, 20, 3; -1, -1, 3, 26]
    !![56, 7, -5, 3; 7, 10, -3, 1; -5, -3, 6, -1; 3, 1, -1, 4]
    !![1, -1/2, 1/2, -1/2; 0, 1, 11/23, -3/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 388/23, 97/4] ![7, 3, 2, 2]
    [1, 2, 0, 0, 2, 0, 4, 0, 4, 2, 6, 4, 8, 4, 4, 4, 6, 2, 12, 10, 10, 10, 12, 6, 16, 10, 14, 8, 14, 8, 20, 0, 12, 12, 16, 16, 18, 8, 14, 18, 18, 10, 24, 12, 20, 26, 20, 8, 24, 14, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![4, -1, -2, 0; -1, 10, 5, 1; -2, 5, 18, -7; 0, 1, -7, 20]
    !![26, 1, 3, 1; 1, 12, -4, -2; 3, -4, 8, 3; 1, -2, 3, 6]
    !![1, -1/4, -1/2, 0; 0, 1, 6/13, 4/39; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 39/4, 194/13, 97/6] ![5, 3, 2, 2]
    [1, 0, 2, 0, 0, 2, 2, 0, 4, 6, 4, 4, 12, 4, 4, 6, 6, 6, 8, 8, 10, 12, 8, 2, 14, 4, 12, 6, 20, 2, 16, 6, 22, 14, 10, 10, 20, 16, 14, 18, 26, 6, 26, 12, 26, 18, 18, 14, 30, 20, 24, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 97 51 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 0, -1; -3, 10, 4, 4; 0, 4, 10, 3; -1, 4, 3, 18]
    !![14, 5, -2, 0; 5, 14, -5, -2; -2, -5, 12, -1; 0, -2, -1, 6]
    !![1, -3/8, 0, -1/8; 0, 1, 32/71, 29/71; 0, 0, 1, 1/6; 0, 0, 0, 1]
    ![8, 71/8, 582/71, 97/6] ![3, 3, 3, 2]
    [1, 0, 0, 0, 2, 4, 4, 2, 0, 6, 2, 2, 6, 2, 8, 6, 16, 6, 10, 0, 12, 12, 8, 4, 20, 2, 8, 12, 12, 2, 18, 10, 10, 12, 14, 10, 20, 14, 24, 12, 26, 16, 24, 14, 16, 14, 10, 16, 26, 18, 36, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 8 → CountedGram 97 51 := ![g0, g1, g2, g3, g4, g5, g6, g7]

private noncomputable def family (i : Fin 7) : SH (Gamma0 97) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 7) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 7) (n : ℕ) (hn : n ≤ 51) :
    coeffLin 97 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 7) (Fin 7) ℤ :=
  !![0, 1, 0, 1, 1, 1, 0; 2, 1, 1, 1, 1, 2, 2; -2, -1, 0, -2, 0, -2, 0; 0, -1, -2, -1, 0, 1, -1; 0, 0, 0, 0, -1, -1, -1; 0, 0, 0, 0, -1, -2, 0; 0, 0, 0, 0, -1, 0, -1]

private theorem sturm : (Gamma0 97).index ≤ 6 * 17 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 7, ∀ n : Fin (17 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 7, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 97 3 (family i) = ∑ j : Fin 7,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace194 : StrictTraceDelta 194 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 7 → ℕ := ![1, 2, 3, 4, 5, 6, 7]
  let leftInverse : Fin 1 → Fin 7 → Fin 7 → ℤ :=
    ![![![-4, -5, 3, 3, 0, -4, -4], ![-4, 7, -9, -3, -6, 8, 8], ![8, -8, 12, 0, 6, -10, -4], ![-8, 8, -6, 0, -6, 10, 4], ![4, -4, 0, 0, 0, -2, -2], ![0, 3, -3, -3, 0, 0, 0], ![2, -5, 3, 3, 6, -4, -4]]]
  exact fixedTrace_of_degeneracy_scaled (N := 194) (M := 97) (p := 3) (B := 51)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 12)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace194

end Paper60.SectionSeven.Brandt.Eight194
