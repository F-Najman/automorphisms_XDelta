import CheckEightInertBase

/-! # The common inert prime 3 at level 146

The lattice data at level 73 come from the Brandt module at 73.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight146

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 73) := ⟨by decide⟩

private def g0 : CountedGram 73 39 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, -1, 0; 1, 4, 1, 1; -1, 1, 22, -10; 0, 1, -10, 42]
    !![44, -12, 3, 1; -12, 22, -2, -1; 3, -2, 4, 1; 1, -1, 1, 2]
    !![1, 1/2, -1/2, 0; 0, 1, 3/7, 2/7; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![2, 7/2, 146/7, 73/2] ![6, 4, 2, 1]
    [1, 2, 4, 0, 6, 0, 0, 2, 8, 2, 0, 10, 4, 4, 6, 12, 10, 8, 8, 0, 4, 12, 26, 20, 16, 10, 16, 20, 14, 4, 32, 18, 16, 8, 24, 20, 26, 12, 4, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 73 39 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 2, 1; 2, 8, 3, -2; 2, 3, 12, 5; 1, -2, 5, 22]
    !![22, -5, -2, -1; -5, 12, -3, 2; -2, -3, 8, -2; -1, 2, -2, 4]
    !![1, 1/2, 1/2, 1/4; 0, 1, 2/7, -5/14; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 7, 73/7, 73/4] ![4, 3, 2, 2]
    [1, 0, 2, 0, 4, 0, 4, 2, 6, 4, 4, 6, 8, 8, 6, 8, 12, 8, 14, 4, 12, 12, 18, 8, 16, 12, 16, 16, 18, 4, 28, 14, 18, 12, 16, 16, 28, 12, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 73 39 :=
  checkedPrimeGram <| checkedGram
    !![6, 2, -3, -3; 2, 8, 1, 2; -3, 1, 12, -1; -3, 2, -1, 16]
    !![20, -7, 6, 5; -7, 12, -3, -3; 6, -3, 8, 2; 5, -3, 2, 6]
    !![1, 1/3, -1/2, -1/2; 0, 1, 3/11, 9/22; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![6, 22/3, 219/22, 73/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 2, 2, 4, 2, 6, 6, 6, 4, 10, 6, 8, 8, 10, 4, 14, 4, 16, 10, 10, 6, 22, 10, 16, 12, 20, 12, 22, 10, 20, 18, 18, 14, 30, 16, 22, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 73 39 :=
  checkedPrimeGram <| checkedGram
    !![6, 2, 1, 0; 2, 10, -4, 3; 1, -4, 10, -4; 0, 3, -4, 14]
    !![14, -4, -3, 0; -4, 10, 4, -1; -3, 4, 10, 2; 0, -1, 2, 6]
    !![1, 1/3, 1/6, 0; 0, 1, -13/28, 9/28; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![6, 28/3, 219/28, 73/6] ![3, 3, 3, 2]
    [1, 0, 0, 2, 0, 4, 6, 4, 2, 4, 10, 0, 12, 2, 10, 6, 10, 6, 14, 14, 18, 10, 4, 4, 22, 10, 10, 10, 20, 14, 20, 6, 26, 20, 16, 16, 34, 10, 32, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 73 39 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, 1; 0, 10, 3, -4; -1, 3, 16, -9; 1, -4, -9, 24]
    !![38, -1, 2, -1; -1, 8, -1, 1; 2, -1, 6, 2; -1, 1, 2, 4]
    !![1, 0, -1/2, 1/2; 0, 1, 3/10, -2/5; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![2, 10, 73/5, 73/4] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 2, 4, 0, 4, 6, 8, 2, 12, 4, 12, 10, 14, 2, 12, 8, 10, 16, 12, 4, 20, 6, 14, 12, 18, 14, 22, 14, 16, 22, 18, 20, 22, 8, 24, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 73 39 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, 1, 1; 1, 10, -2, 3; 1, -2, 12, -6; 1, 3, -6, 16]
    !![20, -2, -3, -2; -2, 8, 1, -1; -3, 1, 8, 3; -2, -1, 3, 6]
    !![1, 1/4, 1/4, 1/4; 0, 1, -3/13, 11/39; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 39/4, 146/13, 73/6] ![4, 2, 2, 2]
    [1, 0, 2, 0, 0, 2, 4, 2, 10, 8, 2, 4, 12, 10, 4, 8, 8, 0, 10, 4, 20, 14, 14, 8, 16, 8, 12, 12, 28, 4, 26, 18, 22, 18, 26, 12, 32, 8, 16, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedGram 73 39 := ![g0, g1, g2, g3, g4, g5]

private noncomputable def family (i : Fin 5) : SH (Gamma0 73) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 5) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 39) :
    coeffLin 73 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, 0, 1, -1, 1; -2, 0, -1, 2, 0; 0, -1, -1, 0, 0; 0, 0, 0, -2, -1; 0, 0, 0, -1, -1]

private theorem sturm : (Gamma0 73).index ≤ 6 * 13 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (13 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 73 3 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace146 : StrictTraceDelta 146 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 10 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let leftInverse : Fin 2 → Fin 5 → Fin 10 → ℤ :=
    ![![![-10, 0, -4, 0, 2, 0, -6, 0, -4, 0], ![2, 0, 8, 0, -4, 0, 0, 0, 2, 0], ![-2, 0, -2, 0, 4, 0, 0, 0, -2, 0], ![-2, 0, -2, 0, 4, 0, -6, 0, -2, 0], ![4, 0, -2, 0, -2, 0, 6, 0, 4, 0]], ![![-4, -9, -10, -3, -4, -9, 6, 6, -4, 6], ![-8, 6, 10, 0, 16, 12, -24, -6, -8, -12], ![26, -6, -4, 0, -28, -6, 36, 6, 14, 12], ![-12, 3, 0, -3, 6, -3, -12, 0, -6, 0], ![-4, 3, 2, 3, 8, 3, -6, -6, 2, -6]]]
  exact fixedTrace_of_degeneracy_scaled (N := 146) (M := 73) (p := 3) (B := 39)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 12)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace146

end Paper60.SectionSeven.Brandt.Eight146
