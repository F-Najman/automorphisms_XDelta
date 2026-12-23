import CheckEightInertBase

/-! # The common inert prime 3 at level 178

The lattice data at level 89 come from the Brandt module at 89.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight178

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 89) := ⟨by decide⟩

private def g0 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 1, 1; 1, 2, 0, 1; 1, 0, 60, 30; 1, 1, 30, 60]
    !![60, -30, -1, 0; -30, 60, 1, -1; -1, 1, 2, -1; 0, -1, -1, 2]
    !![1, 1/2, 1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 3/2, 178/3, 89/2] ![7, 7, 1, 1]
    [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 0, 0, 6, 0, 0, 12, 0, 12, 0, 0, 0, 6, 0, 6, 12, 0, 18, 30, 36, 0, 36, 18, 42, 12, 18, 48, 36, 0, 36, 12, 36, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 0, -1; 2, 4, 1, -1; 0, 1, 30, -15; -1, -1, -15, 30]
    !![30, -15, 1, 1; -15, 30, -1, 0; 1, -1, 4, 2; 1, 0, 2, 4]
    !![1, 1/2, 0, -1/4; 0, 1, 1/3, -1/6; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 3, 89/3, 89/4] ![5, 5, 2, 2]
    [1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 6, 12, 12, 18, 6, 12, 12, 12, 18, 6, 12, 24, 12, 12, 0, 24, 12, 18, 12, 0, 6, 12, 24, 24, 0, 12, 12, 24, 18, 12, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![8, 4, 3, 2; 4, 8, 1, 3; 3, 1, 16, 8; 2, 3, 8, 16]
    !![16, -8, -3, 1; -8, 16, 2, -3; -3, 2, 8, -4; 1, -3, -4, 8]
    !![1, 1/2, 3/8, 1/4; 0, 1, -1/12, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![8, 6, 89/6, 89/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 6, 0, 0, 0, 6, 6, 6, 6, 6, 6, 6, 12, 12, 0, 6, 6, 6, 6, 6, 6, 18, 6, 6, 12, 24, 18, 24, 6, 24, 18, 12, 6, 30, 0, 24, 18, 12, 18, 24, 12, 18, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![10, 5, -4, 5; 5, 10, -4, 6; -4, -4, 14, 3; 5, 6, 3, 16]
    !![14, -3, 4, -4; -3, 16, 5, -6; 4, 5, 10, -5; -4, -6, -5, 10]
    !![1, 1/2, -2/5, 1/2; 0, 1, -4/15, 7/15; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 15/2, 178/15, 89/10] ![3, 4, 3, 3]
    [1, 0, 0, 0, 0, 6, 0, 6, 12, 0, 0, 0, 12, 0, 6, 6, 12, 0, 18, 12, 6, 6, 12, 0, 12, 18, 12, 18, 6, 0, 30, 0, 12, 24, 18, 36, 24, 0, 12, 12, 24, 12, 18, 0, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![12, -6, 3, -5; -6, 12, 2, 3; 3, 2, 12, -6; -5, 3, -6, 12]
    !![12, 6, -3, 2; 6, 12, -5, -3; -3, -5, 12, 6; 2, -3, 6, 12]
    !![1, -1/2, 1/4, -5/12; 0, 1, 7/18, 1/18; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![12, 9, 89/9, 89/12] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 12, 6, 0, 6, 6, 0, 0, 0, 6, 6, 12, 18, 12, 0, 12, 6, 0, 12, 24, 12, 24, 6, 18, 0, 6, 12, 12, 0, 12, 12, 30, 24, 12, 12, 42, 0, 42, 12, 36, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![6, -3, 1, -1; -3, 6, 0, 1; 1, 0, 20, -10; -1, 1, -10, 20]
    !![20, 10, -1, 0; 10, 20, -1, -1; -1, -1, 6, 3; 0, -1, 3, 6]
    !![1, -1/2, 1/6, -1/6; 0, 1, 1/9, 1/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 9/2, 178/9, 89/6] ![4, 4, 2, 2]
    [1, 0, 0, 6, 0, 0, 0, 0, 0, 6, 6, 0, 18, 12, 12, 0, 0, 6, 12, 0, 24, 18, 12, 0, 12, 0, 0, 6, 12, 12, 18, 6, 24, 12, 36, 6, 18, 12, 6, 24, 30, 12, 18, 12, 24, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![10, -5, 0, -1; -5, 10, 1, 1; 0, 1, 12, 6; -1, 1, 6, 12]
    !![12, 6, -1, 1; 6, 12, -1, 0; -1, -1, 10, -5; 1, 0, -5, 10]
    !![1, -1/2, 0, -1/10; 0, 1, 2/15, 1/15; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 15/2, 178/15, 89/10] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 6, 6, 0, 0, 0, 12, 12, 12, 0, 0, 6, 0, 0, 6, 6, 18, 6, 24, 6, 30, 6, 12, 12, 12, 12, 12, 12, 0, 12, 6, 18, 24, 12, 12, 12, 36, 12, 30, 18, 36, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 89 45 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 1, 0; 1, 12, 0, -3; 1, 0, 16, 4; 0, -3, 4, 24]
    !![48, -4, -3, 0; -4, 8, 0, 1; -3, 0, 6, -1; 0, 1, -1, 4]
    !![1, 1/2, 1/2, 0; 0, 1, -1/23, -6/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 356/23, 89/4] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 4, 0, 8, 2, 4, 0, 6, 6, 10, 8, 10, 8, 12, 2, 8, 12, 8, 14, 10, 6, 10, 16, 20, 6, 20, 2, 16, 14, 12, 18, 30, 8, 24, 16, 20, 10, 24, 4, 24, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 8 → CountedGram 89 45 := ![g0, g1, g2, g3, g4, g5, g6, g7]

private noncomputable def family (i : Fin 7) : SH (Gamma0 89) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 7) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 7) (n : ℕ) (hn : n ≤ 45) :
    coeffLin 89 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 7) (Fin 7) ℤ :=
  !![3, 0, 0, 6, 0, 3, 2; 0, 3, 6, 0, 6, 6, 3; 0, 3, 0, 3, 0, 3, 2; 6, 0, 3, 0, 3, 0, 2; -9, -6, -9, -6, -9, -9, -6; 3, 3, 3, 0, 0, 0, 2; 0, 0, 0, 0, 0, 0, -3]

private theorem sturm : (Gamma0 89).index ≤ 6 * 15 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 7, ∀ n : Fin (15 + 1),
    ((3 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 7, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 89 3 (family i) = ∑ j : Fin 7,
      ((A j i : ℂ) / ((3 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace178 : StrictTraceDelta 178 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 7 → ℕ := ![1, 2, 3, 4, 5, 6, 7]
  let leftInverse : Fin 1 → Fin 7 → Fin 7 → ℤ :=
    ![![![0, 9, 0, 0, 0, 0, 0], ![-9, 0, 0, 9, 0, 0, 0], ![-2, -1, -6, -6, -1, -5, 4], ![-6, -3, 0, 0, -3, 3, 3], ![-4, -2, 6, -3, -2, -1, -1], ![2, 1, 6, 6, 10, 5, -4], ![15, -6, -9, -9, -6, -3, -3]]]
  exact fixedTrace_of_degeneracy_scaled (N := 178) (M := 89) (p := 3) (B := 45)
    (by decide) (by decide) family q coeff_family A (d := 3) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 54)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace178

end Paper60.SectionSeven.Brandt.Eight178
