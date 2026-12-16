import CheckEightInertBase

/-! # The common inert prime 5 at level 166

The lattice data at level 83 come from the Brandt module at 83.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight166

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 83) := ⟨by decide⟩

private def g0 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 42, 0; 0, 1, 0, 42]
    !![42, 0, -1, 0; 0, 42, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 83/2, 83/2] ![8, 8, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 8, 16, 8, 16, 28, 8, 24, 16, 8, 16, 16, 20, 8, 24, 0, 20, 40, 0, 16, 8, 16, 48, 16, 32, 24, 32, 0, 48, 20, 60, 8, 40, 8, 48, 16, 32, 32, 24, 16, 48, 8, 32, 24, 52, 16, 32, 32, 40, 16, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 22, 1; 2, 1, 1, 22]
    !![22, 1, -1, -2; 1, 22, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 83/4, 83/4] ![6, 6, 2, 2]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 8, 8, 0, 8, 8, 12, 8, 12, 0, 8, 20, 8, 12, 16, 16, 24, 12, 8, 8, 16, 8, 20, 12, 16, 8, 28, 16, 16, 16, 8, 12, 24, 16, 24, 16, 16, 8, 24, 8, 44, 28, 40, 8, 48, 32, 32, 40, 24, 16, 64, 24, 24, 36, 44, 0, 48, 24, 32, 24, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -3, -2; 0, 8, 2, -3; -3, 2, 12, 0; -2, -3, 0, 12]
    !![12, 0, 3, 2; 0, 12, -2, 3; 3, -2, 8, 0; 2, 3, 0, 8]
    !![1, 0, -3/8, -1/4; 0, 1, 1/4, -3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 83/8, 83/8] ![4, 4, 3, 3]
    [1, 0, 0, 0, 4, 0, 4, 4, 8, 4, 0, 4, 8, 8, 4, 8, 12, 4, 12, 8, 8, 8, 12, 4, 12, 8, 16, 12, 16, 8, 32, 4, 24, 20, 12, 24, 28, 4, 16, 8, 24, 12, 28, 8, 24, 24, 16, 16, 32, 16, 24, 24, 40, 24, 36, 16, 36, 16, 28, 12, 56, 16, 28, 36, 36, 24, 36, 24, 32, 40, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -3, -2; 0, 6, 2, -3; -3, 2, 16, 0; -2, -3, 0, 16]
    !![16, 0, 3, 2; 0, 16, -2, 3; 3, -2, 6, 0; 2, 3, 0, 6]
    !![1, 0, -1/2, -1/3; 0, 1, 1/3, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 83/6, 83/6] ![5, 5, 3, 3]
    [1, 0, 0, 4, 0, 0, 4, 0, 8, 8, 0, 0, 4, 8, 12, 16, 16, 0, 12, 8, 8, 0, 12, 0, 20, 0, 16, 12, 20, 12, 24, 16, 16, 4, 12, 16, 20, 8, 24, 24, 32, 16, 28, 8, 28, 32, 16, 32, 36, 20, 16, 16, 24, 16, 28, 16, 28, 16, 28, 16, 48, 28, 20, 16, 32, 32, 52, 8, 44, 24, 56]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 0, 1; 0, 6, -1, 0; 0, -1, 14, 0; 1, 0, 0, 14]
    !![14, 0, 0, -1; 0, 14, 1, 0; 0, 1, 6, 0; -1, 0, 0, 6]
    !![1, 0, 0, 1/6; 0, 1, -1/6, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 83/6, 83/6] ![4, 4, 3, 3]
    [1, 0, 0, 4, 0, 0, 4, 4, 0, 4, 8, 4, 12, 0, 12, 8, 8, 4, 12, 8, 16, 12, 4, 8, 20, 0, 8, 4, 20, 12, 16, 12, 16, 12, 20, 8, 28, 12, 32, 24, 40, 8, 20, 16, 28, 24, 16, 16, 36, 20, 16, 20, 16, 16, 28, 24, 28, 24, 36, 20, 40, 28, 28, 24, 32, 32, 44, 8, 36, 24, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![10, -4, 1, 0; -4, 10, 0, -1; 1, 0, 10, -4; 0, -1, -4, 10]
    !![10, 4, -1, 0; 4, 10, 0, 1; -1, 0, 10, 4; 0, 1, 4, 10]
    !![1, -2/5, 1/10, 0; 0, 1, 1/21, -5/42; 0, 0, 1, -2/5; 0, 0, 0, 1]
    ![10, 42/5, 415/42, 83/10] ![4, 4, 4, 4]
    [1, 0, 0, 0, 0, 8, 4, 0, 0, 4, 16, 4, 12, 0, 4, 0, 0, 8, 12, 0, 24, 8, 12, 16, 28, 16, 0, 16, 20, 0, 8, 12, 8, 16, 20, 8, 28, 12, 8, 24, 32, 16, 28, 16, 20, 16, 40, 8, 52, 16, 32, 16, 8, 8, 36, 24, 52, 24, 12, 32, 32, 0, 36, 36, 32, 32, 44, 32, 44, 20, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![12, -5, -5, -6; -5, 12, 6, 0; -5, 6, 12, 5; -6, 0, 5, 12]
    !![12, 5, 0, 6; 5, 12, -6, 5; 0, -6, 12, -5; 6, 5, -5, 12]
    !![1, -5/12, -5/12, -1/2; 0, 1, 47/119, -30/119; 0, 0, 1, 5/12; 0, 0, 0, 1]
    ![12, 119/12, 996/119, 83/12] ![4, 4, 4, 4]
    [1, 0, 0, 0, 0, 0, 12, 12, 0, 0, 0, 0, 12, 0, 12, 0, 0, 12, 12, 24, 24, 12, 12, 0, 12, 0, 0, 0, 12, 24, 24, 0, 24, 24, 12, 24, 36, 0, 24, 0, 48, 0, 36, 24, 12, 24, 24, 0, 36, 24, 0, 36, 24, 24, 12, 24, 36, 24, 36, 12, 48, 24, 36, 36, 48, 48, 36, 0, 36, 36, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 83 70 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 1, 0; -1, 12, 3, 2; 1, 3, 16, -3; 0, 2, -3, 22]
    !![46, 5, -4, -1; 5, 8, -2, -1; -4, -2, 6, 1; -1, -1, 1, 4]
    !![1, -1/2, 1/2, 0; 0, 1, 7/23, 4/23; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![2, 23/2, 332/23, 83/4] ![8, 3, 3, 2]
    [1, 2, 0, 0, 2, 0, 4, 0, 8, 2, 6, 6, 8, 0, 8, 8, 8, 10, 12, 8, 12, 12, 8, 2, 12, 10, 18, 18, 20, 2, 22, 14, 16, 12, 12, 20, 28, 4, 14, 20, 18, 10, 28, 4, 24, 28, 24, 12, 38, 20, 32, 14, 40, 24, 32, 12, 24, 20, 36, 20, 48, 22, 24, 36, 46, 36, 40, 20, 30, 34, 34]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 8 → CountedGram 83 70 := ![g0, g1, g2, g3, g4, g5, g6, g7]

private noncomputable def family (i : Fin 7) : SH (Gamma0 83) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 7) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 7) (n : ℕ) (hn : n ≤ 70) :
    coeffLin 83 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 7) (Fin 7) ℤ :=
  !![4, 0, 0, 4, 4, 0, 1; 0, 4, 4, 4, 4, 12, 5; 0, 2, 4, 4, 0, 0, 2; 4, 2, 4, 0, 0, 0, 2; -4, -6, -8, -8, -8, -8, -5; 0, 2, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, -4]

private theorem sturm : (Gamma0 83).index ≤ 6 * 14 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 7, ∀ n : Fin (14 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 5 (q i) n = ∑ j : Fin 7, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 83 5 (family i) = ∑ j : Fin 7,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace166 : StrictTraceDelta 166 5 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 7 → ℕ := ![1, 2, 3, 4, 5, 6, 7]
  let leftInverse : Fin 1 → Fin 7 → Fin 7 → ℤ :=
    ![![![-2, 3, -2, -2, -1, -1, 0], ![-2, -3, 2, 6, 1, 1, 0], ![-2, 3, 6, 6, 1, 7, -4], ![2, -3, -2, -6, -1, -7, 4], ![-2, -1, -2, -2, 1, -1, 0], ![0, 2, 0, 0, 0, 2, 0], ![4, -2, -4, -4, -2, -2, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 166) (M := 83) (p := 5) (B := 70)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 16)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace166

end Paper60.SectionSeven.Brandt.Eight166
