import CheckEightInertBase

/-! # The common inert prime 2 at level 107

The lattice data at level 107 come from the Brandt module at 107.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight107

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 107) := ⟨by decide⟩

private def g0 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 54, 0; 0, 1, 0, 54]
    !![54, 0, -1, 0; 0, 54, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 107/2, 107/2] ![6, 6, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 8, 16, 16, 16, 16, 4, 24, 24, 0, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 28, 1; 2, 1, 1, 28]
    !![28, 1, -1, -2; 1, 28, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 107/4, 107/4] ![4, 4, 1, 1]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 8, 8, 4, 8, 12, 8, 16, 8, 0, 0, 16, 0, 16, 12, 16, 20, 8, 8, 12, 20, 16, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 1, -2; 0, 8, 2, 1; 1, 2, 14, 0; -2, 1, 0, 14]
    !![14, 0, -1, 2; 0, 14, -2, -1; -1, -2, 8, 0; 2, -1, 0, 8]
    !![1, 0, 1/8, -1/4; 0, 1, 1/4, 1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 107/8, 107/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 4, 4, 4, 4, 0, 8, 4, 8, 4, 8, 4, 8, 8, 12, 8, 4, 4, 12, 4, 4, 16, 12, 8, 12, 4, 12, 8, 12, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![12, 5, -5, -6; 5, 14, -8, -5; -5, -8, 14, 0; -6, -5, 0, 14]
    !![14, 0, 5, 6; 0, 14, 8, 5; 5, 8, 14, 5; 6, 5, 5, 12]
    !![1, 5/12, -5/12, -1/2; 0, 1, -71/143, -30/143; 0, 0, 1, -5/12; 0, 0, 0, 1]
    ![12, 143/12, 1284/143, 107/12] ![3, 3, 3, 2]
    [1, 0, 0, 0, 0, 0, 4, 8, 8, 4, 0, 0, 4, 0, 8, 0, 8, 0, 12, 12, 8, 16, 4, 4, 20, 8, 12, 8, 8, 0, 16, 8, 8, 8, 8, 24, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 3, -2; 0, 10, 2, 3; 3, 2, 12, 0; -2, 3, 0, 12]
    !![12, 0, -3, 2; 0, 12, -2, -3; -3, -2, 10, 0; 2, -3, 0, 10]
    !![1, 0, 3/10, -1/5; 0, 1, 1/5, 3/10; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 107/10, 107/10] ![2, 2, 2, 2]
    [1, 0, 0, 0, 0, 4, 4, 0, 4, 4, 4, 4, 8, 4, 4, 4, 8, 4, 8, 0, 8, 4, 12, 8, 12, 12, 8, 8, 12, 4, 24, 8, 16, 12, 16, 12, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -1, 0; 0, 6, 0, -1; -1, 0, 18, 0; 0, -1, 0, 18]
    !![18, 0, 1, 0; 0, 18, 0, 1; 1, 0, 6, 0; 0, 1, 0, 6]
    !![1, 0, -1/6, 0; 0, 1, 0, -1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 107/6, 107/6] ![3, 3, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 4, 0, 4, 12, 4, 8, 8, 8, 0, 4, 4, 8, 8, 20, 12, 12, 8, 12, 4, 8, 0, 16, 8, 16, 4, 8, 8, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![12, 1, 0, 6; 1, 12, 6, 0; 0, 6, 12, -1; 6, 0, -1, 12]
    !![12, -1, 0, -6; -1, 12, -6, 0; 0, -6, 12, 1; -6, 0, 1, 12]
    !![1, 1/12, 0, 1/2; 0, 1, 72/143, -6/143; 0, 0, 1, -1/12; 0, 0, 0, 1]
    ![12, 143/12, 1284/143, 107/12] ![2, 2, 2, 2]
    [1, 0, 0, 0, 0, 0, 12, 0, 0, 0, 0, 12, 12, 12, 0, 0, 0, 0, 12, 0, 0, 0, 12, 24, 12, 24, 12, 0, 24, 0, 24, 0, 24, 12, 0, 0, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 3, 2; 0, 6, -2, 3; 3, -2, 20, 0; 2, 3, 0, 20]
    !![20, 0, -3, -2; 0, 20, 2, -3; -3, 2, 6, 0; -2, -3, 0, 6]
    !![1, 0, 1/2, 1/3; 0, 1, -1/3, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 107/6, 107/6] ![3, 3, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 8, 8, 4, 0, 0, 16, 8, 8, 12, 0, 8, 8, 12, 0, 20, 0, 12, 4, 16, 8, 16, 8, 24, 8, 8, 0, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 0, 1; -1, 18, 8, 4; 0, 8, 22, -1; 1, 4, -1, 20]
    !![58, 5, -2, -4; 5, 8, -3, -2; -2, -3, 6, 1; -4, -2, 1, 6]
    !![1, -1/2, 0, 1/2; 0, 1, 16/35, 9/35; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![2, 35/2, 642/35, 107/6] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 6, 4, 6, 12, 0, 6, 12, 8, 4, 8, 0, 12, 4, 12, 6, 12, 6, 4, 10, 12, 4, 18, 8, 20, 0, 14, 6, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 107 36 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, 2, 2; -1, 8, 1, 0; 2, 1, 10, 3; 2, 0, 3, 28]
    !![20, 3, -4, -1; 3, 14, -2, 0; -4, -2, 12, -1; -1, 0, -1, 4]
    !![1, -1/6, 1/3, 1/3; 0, 1, 8/47, 2/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 428/47, 107/4] ![3, 3, 2, 1]
    [1, 0, 0, 2, 2, 2, 4, 0, 6, 0, 4, 0, 4, 2, 10, 2, 4, 2, 10, 12, 8, 10, 8, 10, 12, 4, 18, 10, 10, 10, 14, 4, 12, 16, 14, 14, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 10 → CountedGram 107 36 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9]

private noncomputable def family (i : Fin 9) : SH (Gamma0 107) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 9) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 9) (n : ℕ) (hn : n ≤ 36) :
    coeffLin 107 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 9) (Fin 9) ℤ :=
  !![-8, -4, -8, -8, -8, -8, -8, -2, -8; 8, 0, 8, 4, 0, 0, 0, -4, 8; 0, 4, 0, 0, 4, 0, 0, 5, 1; 0, 4, 0, 4, 0, 0, 8, 6, 2; 0, 0, 4, 0, 0, 12, 4, 1, 3; 0, 0, 0, 0, 4, 0, 0, 1, 1; 0, 0, 0, 4, 4, 0, 0, 1, 3; 0, 0, 0, 0, 0, 0, 0, 0, -4; 0, 0, 0, 0, 0, 0, 0, -4, -4]

private theorem sturm : (Gamma0 107).index ≤ 6 * 18 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 9, ∀ n : Fin (18 + 1),
    ((4 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 9, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 107 2 (family i) = ∑ j : Fin 9,
      ((A j i : ℂ) / ((4 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace107 : StrictTraceDelta 107 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 9 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9]
  let leftInverse : Fin 1 → Fin 9 → Fin 9 → ℤ :=
    ![![![-8, 16, -4, -4, -6, -2, -4, 2, 0], ![-20, -10, 0, 20, 10, 0, 10, -10, 0], ![10, 5, 0, -10, -5, 0, 5, 5, 0], ![-24, -2, -12, -12, 12, -6, -2, -4, 0], ![-10, 15, 20, 10, -5, 10, -5, 5, 20], ![2, 1, -4, 6, -1, 8, 1, -3, 0], ![2, -9, -4, -14, 9, -12, 11, -13, -20], ![24, -8, -8, -8, -12, -4, -8, 4, 0], ![16, -12, 8, 8, -8, 4, -12, 16, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 107) (M := 107) (p := 2) (B := 36)
    (by decide) (by decide) family q coeff_family A (d := 4) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 80)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace107

end Paper60.SectionSeven.Brandt.Eight107
