import CheckEightInertBase

/-! # The common inert prime 3 at level 79

The lattice data at level 79 come from the Brandt module at 79.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight79

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 79) := ⟨by decide⟩

private def g0 : CountedGram 79 42 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 40, 0; 0, 1, 0, 40]
    !![40, 0, -1, 0; 0, 40, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 79/2, 79/2] ![6, 6, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 16, 16, 8, 16, 16, 12, 32, 16, 0, 24, 16, 16, 12, 16, 8, 16, 36, 8, 16, 0, 32, 40, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 79 42 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, -1, 0; 0, 4, 0, -1; -1, 0, 20, 0; 0, -1, 0, 20]
    !![20, 0, 1, 0; 0, 20, 0, 1; 1, 0, 4, 0; 0, 1, 0, 4]
    !![1, 0, -1/4, 0; 0, 1, 0, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 79/4, 79/4] ![4, 4, 2, 2]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 12, 4, 8, 12, 0, 8, 8, 0, 20, 8, 16, 16, 12, 8, 16, 4, 20, 16, 16, 16, 8, 20, 8, 24, 16, 8, 20, 0, 20, 8, 28, 16, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 79 42 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -1, 0; 0, 8, 0, -1; -1, 0, 10, 0; 0, -1, 0, 10]
    !![10, 0, 1, 0; 0, 10, 0, 1; 1, 0, 8, 0; 0, 1, 0, 8]
    !![1, 0, -1/8, 0; 0, 1, 0, -1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 79/8, 79/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 4, 0, 0, 8, 8, 8, 0, 8, 8, 8, 8, 8, 0, 8, 4, 16, 8, 4, 12, 24, 8, 20, 24, 16, 8, 24, 16, 16, 8, 8, 8, 28, 8, 16, 16, 24, 16, 40]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 79 42 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -1, -4; 0, 8, -4, -1; -1, -4, 12, 1; -4, -1, 1, 12]
    !![12, 1, 1, 4; 1, 12, 4, 1; 1, 4, 8, 0; 4, 1, 0, 8]
    !![1, 0, -1/8, -1/2; 0, 1, -1/2, -1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 79/8, 79/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 0, 8, 0, 4, 8, 0, 12, 8, 4, 8, 0, 4, 8, 8, 16, 20, 8, 12, 0, 16, 12, 12, 8, 24, 0, 32, 12, 24, 16, 16, 8, 28, 8, 16, 24, 32, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 79 42 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -2, 1; 0, 6, -1, -2; -2, -1, 14, 0; 1, -2, 0, 14]
    !![14, 0, 2, -1; 0, 14, 1, 2; 2, 1, 6, 0; -1, 2, 0, 6]
    !![1, 0, -1/3, 1/6; 0, 1, -1/6, -1/3; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 79/6, 79/6] ![3, 3, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 4, 4, 4, 4, 4, 12, 0, 12, 12, 12, 8, 12, 4, 8, 4, 16, 4, 20, 8, 4, 12, 20, 8, 20, 4, 24, 16, 24, 20, 28, 16, 24, 20, 28, 8, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 79 42 :=
  checkedPrimeGram <| checkedGram
    !![10, -5, 0, 4; -5, 12, 4, -4; 0, 4, 10, -5; 4, -4, -5, 12]
    !![12, 5, -4, -4; 5, 10, -4, 0; -4, -4, 12, 5; -4, 0, 5, 10]
    !![1, -1/2, 0, 2/5; 0, 1, 8/19, -4/19; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![10, 19/2, 158/19, 79/10] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 4, 8, 8, 4, 0, 4, 0, 8, 0, 8, 8, 16, 8, 16, 4, 8, 16, 8, 12, 16, 16, 8, 0, 16, 8, 32, 0, 24, 8, 16, 24, 32, 24, 12, 24, 24, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 79 42 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, -1, 0; -1, 12, -4, -4; -1, -4, 16, 5; 0, -4, 5, 22]
    !![44, 5, 4, 0; 5, 8, 2, 1; 4, 2, 6, -1; 0, 1, -1, 4]
    !![1, -1/2, -1/2, 0; 0, 1, -9/23, -8/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 316/23, 79/4] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 4, 0, 8, 4, 8, 2, 8, 8, 8, 8, 6, 0, 10, 10, 18, 10, 12, 10, 16, 14, 14, 20, 16, 4, 20, 2, 14, 16, 20, 16, 32, 8, 14, 12, 20, 8, 34]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 7 → CountedGram 79 42 := ![g0, g1, g2, g3, g4, g5, g6]

private noncomputable def family (i : Fin 6) : SH (Gamma0 79) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 6) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 6) (n : ℕ) (hn : n ≤ 42) :
    coeffLin 79 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 4, 0, 4, 1; 0, 4, 0, 2, 0, 2; 4, 0, 0, 2, 0, 1; -8, -4, -4, -6, -8, -3; 4, 0, 0, 0, 4, 0; 0, 0, 0, 0, 0, -2]

private theorem sturm : (Gamma0 79).index ≤ 6 * 14 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 6, ∀ n : Fin (14 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 6, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 79 3 (family i) = ∑ j : Fin 6,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace79 : StrictTraceDelta 79 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]
  let leftInverse : Fin 1 → Fin 6 → Fin 6 → ℤ :=
    ![![![-4, 6, -3, -2, -2, -1], ![-4, -6, -1, 2, 2, -3], ![0, 0, 4, 8, 0, 4], ![0, 0, 8, 0, 0, 0], ![-4, 2, -5, -6, 2, 1], ![8, -4, -6, -4, -4, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 79) (M := 79) (p := 3) (B := 42)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 32)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace79

end Paper60.SectionSeven.Brandt.Eight79
