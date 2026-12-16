import CheckEightInertBase

/-! # The common inert prime 3 at level 103

The lattice data at level 103 come from the Brandt module at 103.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight103

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 103) := ⟨by decide⟩

private def g0 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 52, 0; 0, 1, 0, 52]
    !![52, 0, -1, 0; 0, 52, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 103/2, 103/2] ![7, 7, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 16, 16, 8, 24, 16, 0, 28, 16, 8, 16, 20, 24, 8, 16, 8, 24, 32, 0, 16, 8, 8, 32, 16, 4, 28, 16, 24, 24, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, -1, 0; 0, 4, 0, -1; -1, 0, 26, 0; 0, -1, 0, 26]
    !![26, 0, 1, 0; 0, 26, 0, 1; 1, 0, 4, 0; 0, 1, 0, 4]
    !![1, 0, -1/4, 0; 0, 1, 0, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 103/4, 103/4] ![5, 5, 2, 2]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 4, 4, 8, 16, 0, 12, 4, 8, 16, 8, 4, 8, 8, 12, 16, 8, 8, 16, 16, 24, 8, 20, 8, 28, 16, 4, 8, 8, 20, 24, 8, 8, 8, 20, 16, 16, 12, 20, 24, 24, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 0; 0, 8, 0, 3; 3, 0, 14, 0; 0, 3, 0, 14]
    !![14, 0, -3, 0; 0, 14, 0, -3; -3, 0, 8, 0; 0, -3, 0, 8]
    !![1, 0, 3/8, 0; 0, 1, 0, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 103/8, 103/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 4, 8, 0, 0, 8, 8, 0, 8, 8, 8, 4, 8, 0, 8, 16, 8, 8, 16, 8, 4, 0, 8, 4, 16, 8, 16, 24, 16, 8, 28, 8, 12, 8, 24, 8, 32, 24, 16, 24, 28, 0, 16, 8, 24, 8, 24, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 4; 0, 8, 4, 3; 3, 4, 16, 3; 4, 3, 3, 16]
    !![16, 3, -3, -4; 3, 16, -4, -3; -3, -4, 8, 0; -4, -3, 0, 8]
    !![1, 0, 3/8, 1/2; 0, 1, 1/2, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 103/8, 103/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 12, 8, 0, 0, 0, 4, 0, 8, 20, 8, 16, 4, 8, 8, 0, 12, 0, 0, 12, 8, 4, 0, 24, 8, 32, 16, 16, 16, 28, 0, 12, 16, 24, 4, 32, 16, 8, 24, 28, 0, 8, 20, 8, 8, 28, 16, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![12, 5, 4, 0; 5, 12, 0, -4; 4, 0, 12, 5; 0, -4, 5, 12]
    !![12, -5, -4, 0; -5, 12, 0, 4; -4, 0, 12, -5; 0, 4, -5, 12]
    !![1, 5/12, 1/3, 0; 0, 1, -20/119, -48/119; 0, 0, 1, 5/12; 0, 0, 0, 1]
    ![12, 119/12, 1236/119, 103/12] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 8, 4, 4, 8, 0, 0, 8, 0, 4, 0, 8, 12, 8, 8, 8, 0, 16, 16, 8, 8, 8, 8, 16, 4, 24, 8, 8, 8, 12, 16, 16, 0, 16, 16, 32, 0, 24, 0, 24, 32, 16, 8, 40, 24, 16, 8, 20, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 2, -1; 0, 6, 1, 2; 2, 1, 18, 0; -1, 2, 0, 18]
    !![18, 0, -2, 1; 0, 18, -1, -2; -2, -1, 6, 0; 1, -2, 0, 6]
    !![1, 0, 1/3, -1/6; 0, 1, 1/6, 1/3; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 103/6, 103/6] ![4, 4, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 4, 4, 4, 8, 4, 8, 8, 4, 4, 12, 8, 12, 4, 8, 4, 20, 4, 8, 12, 20, 4, 12, 4, 12, 4, 16, 8, 16, 4, 20, 16, 24, 12, 12, 12, 28, 16, 20, 8, 36, 16, 24, 32, 20, 12, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 4, -1; 0, 10, 1, 4; 4, 1, 12, 0; -1, 4, 0, 12]
    !![12, 0, -4, 1; 0, 12, -1, -4; -4, -1, 10, 0; 1, -4, 0, 10]
    !![1, 0, 2/5, -1/10; 0, 1, 1/10, 2/5; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 103/10, 103/10] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 4, 4, 4, 0, 0, 8, 4, 12, 4, 8, 4, 0, 0, 4, 4, 12, 8, 12, 0, 24, 12, 12, 8, 16, 12, 16, 8, 4, 12, 4, 12, 20, 16, 16, 12, 20, 8, 20, 8, 24, 16, 4, 20, 44, 8, 28, 12, 24, 12, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 0, -1; -1, 12, -1, 6; 0, -1, 18, 4; -1, 6, 4, 30]
    !![54, 4, 0, 1; 4, 10, 1, -2; 0, 1, 6, -1; 1, -2, -1, 4]
    !![1, -1/2, 0, -1/2; 0, 1, -2/23, 11/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 412/23, 103/4] ![7, 3, 2, 2]
    [1, 2, 0, 0, 2, 0, 4, 0, 4, 4, 4, 0, 4, 4, 4, 6, 14, 4, 12, 6, 12, 4, 8, 6, 8, 6, 14, 16, 12, 6, 18, 8, 14, 12, 18, 16, 20, 4, 10, 16, 20, 6, 24, 8, 16, 24, 16, 8, 20, 10, 22, 20, 14, 8, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 103 54 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, -2, -1; 1, 14, 0, 3; -2, 0, 16, -5; -1, 3, -5, 16]
    !![30, -3, 5, 4; -3, 8, -1, -2; 5, -1, 8, 3; 4, -2, 3, 8]
    !![1, 1/4, -1/2, -1/4; 0, 1, 2/55, 13/55; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![4, 55/4, 824/55, 103/8] ![5, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 2, 10, 2, 4, 4, 8, 6, 4, 8, 8, 4, 8, 0, 12, 12, 4, 2, 8, 10, 4, 8, 12, 8, 18, 16, 22, 14, 8, 12, 32, 4, 18, 8, 16, 2, 28, 20, 20, 20, 26, 4, 24, 12, 14, 12, 34, 8, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 9 → CountedGram 103 54 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8]

private noncomputable def family (i : Fin 8) : SH (Gamma0 103) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 8) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 8) (n : ℕ) (hn : n ≤ 54) :
    coeffLin 103 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 8) (Fin 8) ℤ :=
  !![0, 0, 0, 4, 0, 2, 1, 1; 0, 4, 0, 0, 0, 2, 0, 2; 0, 0, 0, 0, 2, 2, 1, 1; 4, 0, 0, 0, 2, 0, 1, 1; -8, -8, -4, -4, -6, -8, -3, -7; 4, 4, 4, 0, 0, 2, 1, 4; 0, 0, 0, 0, 0, 0, -2, 0; 0, 0, 0, 0, 0, 0, 0, -2]

private theorem sturm : (Gamma0 103).index ≤ 6 * 18 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 8, ∀ n : Fin (18 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 8, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 103 3 (family i) = ∑ j : Fin 8,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace103 : StrictTraceDelta 103 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8]
  let leftInverse : Fin 1 → Fin 8 → Fin 8 → ℤ :=
    ![![![-18, 16, -11, 8, -5, 1, -6, -6], ![22, -4, 15, 12, -11, -9, 26, -2], ![-32, -12, -4, 8, 16, 8, -20, 8], ![-4, 16, 10, 8, 2, 22, 8, 8], ![0, 0, 28, 0, 0, 0, 0, 0], ![-24, -16, -24, -8, 12, -8, -8, -8], ![32, -16, -24, -8, -16, -8, -8, -8], ![12, 8, -2, -24, -6, -10, 4, 4]]]
  exact fixedTrace_of_degeneracy_scaled (N := 103) (M := 103) (p := 3) (B := 54)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 112)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace103

end Paper60.SectionSeven.Brandt.Eight103
