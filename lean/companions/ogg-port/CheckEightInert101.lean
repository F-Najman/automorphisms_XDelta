import CheckEightInertBase

/-! # The common inert prime 2 at level 101

The lattice data at level 101 come from the Brandt module at 101.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight101

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 101) := ⟨by decide⟩

private def g0 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 26, 1; -1, -2, 1, 52]
    !![52, 1, 2, 1; 1, 26, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 101/4, 101/2] ![5, 4, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 4, 4, 4, 4, 4, 10, 4, 10, 12, 4, 4, 8, 4, 4, 14, 12, 8, 16, 4, 12, 4, 18, 12, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 8, 3, 2; 1, 3, 14, 1; 1, 2, 1, 26]
    !![26, 1, -2, -1; 1, 14, -3, -1; -2, -3, 8, 0; -1, -1, 0, 4]
    !![1, 0, 1/4, 1/4; 0, 1, 3/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 101/8, 101/4] ![4, 3, 2, 1]
    [1, 0, 2, 0, 2, 0, 4, 2, 6, 2, 2, 2, 4, 4, 6, 4, 6, 6, 12, 6, 10, 10, 10, 6, 16, 10, 10, 10, 10, 8, 16, 6, 22, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 3, 1; -1, 8, -1, -3; 3, -1, 14, -1; 1, -3, -1, 14]
    !![14, 1, -3, -1; 1, 14, 1, 3; -3, 1, 8, 1; -1, 3, 1, 8]
    !![1, -1/8, 3/8, 1/8; 0, 1, -5/63, -23/63; 0, 0, 1, -1/8; 0, 0, 0, 1]
    ![8, 63/8, 808/63, 101/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 6, 4, 2, 4, 0, 12, 6, 6, 2, 8, 8, 6, 0, 12, 16, 8, 4, 12, 4, 10, 12, 6, 8, 18, 8, 8, 6, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![8, 3, 3, 0; 3, 8, 0, -3; 3, 0, 16, 6; 0, -3, 6, 16]
    !![16, -6, -3, 0; -6, 16, 0, 3; -3, 0, 8, -3; 0, 3, -3, 8]
    !![1, 3/8, 3/8, 0; 0, 1, -9/55, -24/55; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 55/8, 808/55, 101/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 2, 0, 0, 4, 4, 6, 6, 8, 0, 4, 10, 16, 4, 4, 4, 6, 6, 10, 4, 8, 4, 8, 14, 12, 8, 26, 12, 16, 14, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![10, -5, 3, 3; -5, 10, -5, 2; 3, -5, 16, 6; 3, 2, 6, 16]
    !![16, 10, 2, -5; 10, 20, 7, -7; 2, 7, 10, -5; -5, -7, -5, 10]
    !![1, -1/2, 3/10, 3/10; 0, 1, -7/15, 7/15; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 15/2, 202/15, 101/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 6, 0, 0, 12, 0, 6, 6, 0, 0, 0, 18, 12, 0, 12, 0, 6, 6, 18, 0, 24, 0, 0, 6, 12, 0, 30, 24, 24, 18, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![10, 3, -3, -1; 3, 10, -1, -3; -3, -1, 12, -3; -1, -3, -3, 12]
    !![12, -3, 3, 1; -3, 12, 1, 3; 3, 1, 10, 3; 1, 3, 3, 10]
    !![1, 3/10, -3/10, -1/10; 0, 1, -1/91, -27/91; 0, 0, 1, -3/10; 0, 0, 0, 1]
    ![10, 91/10, 1010/91, 101/10] ![2, 2, 2, 2]
    [1, 0, 0, 0, 0, 4, 4, 2, 4, 2, 8, 4, 4, 2, 6, 10, 4, 0, 10, 4, 12, 4, 8, 8, 24, 4, 6, 8, 18, 8, 18, 12, 16, 14, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![6, -3, 0, -1; -3, 10, -1, 1; 0, -1, 12, -6; -1, 1, -6, 20]
    !![20, 6, 1, 1; 6, 12, 1, 0; 1, 1, 10, 3; 1, 0, 3, 6]
    !![1, -1/2, 0, -1/6; 0, 1, -2/17, 1/17; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 17/2, 202/17, 101/6] ![3, 2, 2, 2]
    [1, 0, 0, 2, 0, 4, 2, 0, 0, 4, 8, 4, 10, 0, 8, 8, 8, 2, 8, 4, 12, 2, 8, 8, 14, 6, 12, 10, 20, 8, 20, 8, 8, 20, 6]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![6, -3, 0, 1; -3, 12, -5, -3; 0, -5, 12, 6; 1, -3, 6, 20]
    !![20, 6, 3, -1; 6, 12, 5, 0; 3, 5, 12, -3; -1, 0, -3, 6]
    !![1, -1/2, 0, 1/6; 0, 1, -10/21, -5/21; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![6, 21/2, 202/21, 101/6] ![3, 2, 2, 2]
    [1, 0, 0, 2, 0, 0, 6, 4, 0, 4, 4, 0, 10, 8, 8, 0, 0, 6, 12, 4, 16, 10, 4, 8, 18, 10, 16, 6, 16, 8, 8, 0, 8, 8, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 101 34 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, 0; 0, 16, -3, 7; -1, -3, 20, 5; 0, 7, 5, 22]
    !![52, 1, 3, -1; 1, 8, 2, -3; 3, 2, 6, -2; -1, -3, -2, 6]
    !![1, 0, -1/2, 0; 0, 1, -3/16, 7/16; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![2, 16, 303/16, 101/6] ![5, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 4, 2, 14, 4, 4, 8, 18, 8, 4, 0, 8, 12, 8, 4, 4, 2, 10, 16, 16, 2, 20, 0, 10, 16, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 9 → CountedGram 101 34 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8]

private noncomputable def family (i : Fin 8) : SH (Gamma0 101) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 8) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 8) (n : ℕ) (hn : n ≤ 34) :
    coeffLin 101 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-4, 0, 0, -4, -4, -4, -4, 2; 2, 0, 0, 0, 2, 0, 0, -1; 2, 0, 0, 6, 0, 0, 0, -1; 0, 0, 2, 0, 0, 0, 0, 1; 0, 2, 0, 0, 0, 4, 0, 1; 0, 0, 0, 0, 4, 0, 2, 0; 0, 0, 0, 0, 0, 2, 4, 0; 0, 0, 0, 0, 0, 0, 0, 0]

private theorem sturm : (Gamma0 101).index ≤ 6 * 17 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 8, ∀ n : Fin (17 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 8, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 101 2 (family i) = ∑ j : Fin 8,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace101 : StrictTraceDelta 101 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8]
  let leftInverse : Fin 1 → Fin 8 → Fin 8 → ℤ :=
    ![![![-30, 48, -16, -16, -12, -8, -4, -2], ![9, 18, 3, 3, 9, -12, 21, -3], ![-21, -42, 5, 32, -3, 16, -19, 4], ![-9, -18, 15, -12, -9, -6, -3, 12], ![57, 6, -29, 25, 39, 26, 13, -7], ![-33, 42, 4, -23, 3, -25, 1, -13], ![-27, -54, 18, -9, -27, 9, -9, 9], ![24, -6, -16, -16, -12, -8, -4, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 101) (M := 101) (p := 2) (B := 34)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 108)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace101

end Paper60.SectionSeven.Brandt.Eight101
