import CheckEightInertBase

/-! # The common inert prime 2 at level 131

The lattice data at level 131 come from the Brandt module at 131.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight131

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 131) := ⟨by decide⟩

private def g0 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 66, 0; 0, 1, 0, 66]
    !![66, 0, -1, 0; 0, 66, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 131/2, 131/2] ![6, 6, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0, 4, 8, 24, 8, 20, 24, 0, 24, 24, 8, 16, 16, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 34, 1; 2, 1, 1, 34]
    !![34, 1, -1, -2; 1, 34, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 131/4, 131/4] ![4, 4, 1, 1]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 4, 8, 12, 0, 16, 8, 8, 8, 8, 0, 8, 16, 0, 8, 8, 8, 20, 4, 16, 12, 20, 8, 8, 20, 16, 8, 24, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -3, -2; 0, 8, 2, -3; -3, 2, 18, 0; -2, -3, 0, 18]
    !![18, 0, 3, 2; 0, 18, -2, 3; 3, -2, 8, 0; 2, 3, 0, 8]
    !![1, 0, -3/8, -1/4; 0, 1, 1/4, -3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 131/8, 131/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 4, 4, 4, 4, 0, 0, 4, 12, 4, 8, 4, 12, 12, 12, 4, 4, 4, 0, 8, 4, 8, 8, 12, 12, 4, 8, 4, 24, 4, 8, 12, 20, 8, 28, 4, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 5, -2; 0, 10, 2, 5; 5, 2, 16, 0; -2, 5, 0, 16]
    !![16, 0, -5, 2; 0, 16, -2, -5; -5, -2, 10, 0; 2, -5, 0, 10]
    !![1, 0, 1/2, -1/5; 0, 1, 1/5, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 131/10, 131/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 8, 0, 4, 8, 0, 0, 4, 8, 8, 0, 12, 0, 4, 8, 8, 0, 16, 16, 0, 4, 12, 0, 12, 0, 16, 16, 8, 0, 20, 8, 8, 12, 28, 16, 28, 0, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, -3, 0; 0, 10, 0, -3; -3, 0, 14, 0; 0, -3, 0, 14]
    !![14, 0, 3, 0; 0, 14, 0, 3; 3, 0, 10, 0; 0, 3, 0, 10]
    !![1, 0, -3/10, 0; 0, 1, 0, -3/10; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 131/10, 131/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 4, 0, 4, 4, 0, 8, 0, 12, 4, 8, 0, 4, 0, 12, 4, 8, 0, 8, 8, 8, 12, 12, 8, 12, 0, 8, 12, 8, 16, 20, 8, 8, 4, 12, 16, 20, 20, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![14, 7, -4, -4; 7, 14, -4, 0; -4, -4, 14, 7; -4, 0, 7, 14]
    !![14, -7, 0, 4; -7, 14, 4, -4; 0, 4, 14, -7; 4, -4, -7, 14]
    !![1, 1/2, -2/7, -2/7; 0, 1, -4/21, 4/21; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![14, 21/2, 262/21, 131/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 12, 0, 0, 12, 0, 0, 0, 12, 0, 0, 0, 12, 0, 12, 12, 0, 0, 24, 0, 0, 24, 12, 0, 12, 0, 24, 12, 0, 24, 12, 0, 0, 0, 12, 24, 12, 24, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![12, 0, 6, -5; 0, 12, 5, 6; 6, 5, 16, 0; -5, 6, 0, 16]
    !![16, 0, -6, 5; 0, 16, -5, -6; -6, -5, 12, 0; 5, -6, 0, 12]
    !![1, 0, 1/2, -5/12; 0, 1, 5/12, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![12, 12, 131/12, 131/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 0, 8, 8, 0, 4, 4, 0, 0, 0, 8, 0, 8, 8, 8, 12, 12, 8, 4, 4, 4, 0, 8, 8, 20, 16, 16, 8, 8, 0, 8, 8, 8, 8, 24, 0, 28, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![12, -3, 2, 0; -3, 12, 0, -2; 2, 0, 12, -3; 0, -2, -3, 12]
    !![12, 3, -2, 0; 3, 12, 0, 2; -2, 0, 12, 3; 0, 2, 3, 12]
    !![1, -1/4, 1/6, 0; 0, 1, 2/45, -8/45; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![12, 45/4, 524/45, 131/12] ![2, 2, 2, 2]
    [1, 0, 0, 0, 0, 0, 8, 0, 0, 4, 4, 0, 8, 8, 4, 4, 0, 8, 4, 8, 4, 0, 0, 8, 16, 0, 16, 0, 12, 8, 20, 8, 8, 8, 16, 16, 12, 8, 16, 8, 20, 0, 4, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 0, 1; 0, 6, -1, 0; 0, -1, 22, 0; 1, 0, 0, 22]
    !![22, 0, 0, -1; 0, 22, 1, 0; 0, 1, 6, 0; -1, 0, 0, 6]
    !![1, 0, 0, 1/6; 0, 1, -1/6, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 131/6, 131/6] ![3, 3, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 4, 4, 8, 12, 8, 0, 8, 0, 0, 4, 4, 8, 20, 12, 12, 12, 16, 0, 12, 0, 8, 8, 8, 4, 16, 8, 24, 8, 16, 4, 12, 0, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -2, -3; 0, 6, -3, -2; -2, -3, 24, 2; -3, -2, 2, 24]
    !![24, 2, 2, 3; 2, 24, 3, 2; 2, 3, 6, 0; 3, 2, 0, 6]
    !![1, 0, -1/3, -1/2; 0, 1, -1/2, -1/3; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 131/6, 131/6] ![4, 4, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 12, 8, 0, 8, 0, 8, 8, 8, 8, 0, 4, 8, 12, 0, 20, 4, 16, 0, 20, 8, 8, 8, 16, 8, 16, 0, 16, 16, 8, 0, 4, 0, 4]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![12, 6, 0, 1; 6, 14, 1, 1; 0, 1, 12, 6; 1, 1, 6, 14]
    !![14, -6, 1, -1; -6, 12, -1, 0; 1, -1, 14, -6; -1, 0, -6, 12]
    !![1, 1/2, 0, 1/12; 0, 1, 1/11, 1/22; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![12, 11, 131/11, 131/12] ![3, 2, 3, 2]
    [1, 0, 0, 0, 0, 0, 4, 8, 0, 0, 0, 0, 12, 4, 16, 4, 0, 0, 0, 8, 0, 0, 4, 0, 20, 8, 12, 8, 24, 8, 20, 0, 8, 16, 0, 20, 8, 8, 16, 0, 0, 12, 4, 16, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 131 44 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 0, -1; -1, 20, -6, -3; 0, -6, 22, -9; -1, -3, -9, 28]
    !![70, 5, 3, 4; 5, 8, 3, 2; 3, 3, 8, 3; 4, 2, 3, 6]
    !![1, -1/2, 0, -1/2; 0, 1, -4/13, -7/39; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![2, 39/2, 262/13, 131/6] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 4, 2, 8, 0, 4, 8, 16, 8, 4, 0, 14, 8, 8, 0, 4, 6, 4, 14, 8, 8, 4, 4, 4, 4, 10, 10, 30, 0, 10, 14, 16, 6, 20, 12, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 12 → CountedGram 131 44 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]

private noncomputable def family (i : Fin 11) : SH (Gamma0 131) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 11) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 11) (n : ℕ) (hn : n ≤ 44) :
    coeffLin 131 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-8, -4, -8, -8, -8, -8, -8, -8, -8, -8, -2; 8, 0, 8, 0, 0, 8, 0, 0, 0, 0, -6; 0, 4, 0, 4, 0, 0, 0, 0, 0, 0, 5; 0, 0, 4, 0, 12, 0, 4, 0, 0, 0, -1; 0, 0, 0, 4, 0, 0, 0, 0, 0, 0, 1; 0, 4, 0, 0, 0, 0, 0, 4, 0, 0, 5; 0, 0, 0, 4, 0, 0, 0, 0, 8, 0, 1; 0, 0, 0, 0, 0, 4, 0, 0, 4, 4, -1; 0, 0, 0, 0, 0, 0, 8, 4, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 4, 0, 8, 1; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

private theorem sturm : (Gamma0 131).index ≤ 6 * 22 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 11, ∀ n : Fin (22 + 1),
    ((4 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 11, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 131 2 (family i) = ∑ j : Fin 11,
      ((A j i : ℂ) / ((4 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace131 : StrictTraceDelta 131 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 11 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let leftInverse : Fin 1 → Fin 11 → Fin 11 → ℤ :=
    ![![![-48, 98, -24, -28, -24, -18, -12, -8, -4, -2, 0], ![-52, -98, 24, 128, 24, 18, 12, 8, 4, 2, 0], ![-6, -44, -28, -16, 22, 4, -14, 24, -38, 6, 0], ![-90, 40, -20, -40, 30, -40, -10, -40, 30, -10, 0], ![22, -22, 36, -8, -14, 2, 18, 12, 6, 28, 0], ![32, 43, 16, -48, -34, -13, 8, 22, 36, -7, 0], ![-22, -28, -36, 8, 14, 48, -18, -12, -6, 22, 0], ![-20, 145, 40, -20, -10, 5, 20, -70, 40, -5, 100], ![20, -145, 60, 20, 10, -5, -20, 70, -40, 5, -100], ![12, 13, -44, 32, 6, 17, 28, 2, -24, -37, 0], ![104, -4, -48, -56, -48, -36, -24, -16, -8, -4, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 131) (M := 131) (p := 2) (B := 44)
    (by decide) (by decide) family q coeff_family A (d := 4) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 400)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace131

end Paper60.SectionSeven.Brandt.Eight131
