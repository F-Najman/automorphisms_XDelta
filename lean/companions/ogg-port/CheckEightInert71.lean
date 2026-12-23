import CheckEightInertBase

/-! # The common inert prime 7 at level 71

The lattice data at level 71 come from the Brandt module at 71.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight71

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 71) := ⟨by decide⟩

private def g0 : CountedGram 71 84 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 36, 0; 0, 1, 0, 36]
    !![36, 0, -1, 0; 0, 36, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 71/2, 71/2] ![9, 9, 2, 2]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 12, 16, 16, 16, 16, 0, 24, 28, 8, 16, 16, 24, 8, 16, 4, 16, 40, 0, 36, 8, 40, 32, 40, 8, 48, 16, 32, 24, 16, 16, 56, 36, 44, 0, 24, 8, 64, 16, 48, 16, 40, 0, 40, 24, 32, 16, 36, 16, 48, 16, 72, 32, 0, 4, 52, 56, 32, 32, 64, 0, 80, 32, 56, 36, 24, 16, 96]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 71 84 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, -1, 0; 0, 4, 0, -1; -1, 0, 18, 0; 0, -1, 0, 18]
    !![18, 0, 1, 0; 0, 18, 0, 1; 1, 0, 4, 0; 0, 1, 0, 4]
    !![1, 0, -1/4, 0; 0, 1, 0, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 71/4, 71/4] ![6, 6, 3, 3]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 4, 12, 8, 12, 0, 8, 4, 4, 16, 16, 12, 20, 16, 8, 8, 16, 8, 16, 24, 16, 8, 16, 8, 20, 16, 24, 0, 20, 12, 28, 24, 24, 8, 40, 8, 24, 36, 24, 24, 52, 32, 44, 24, 32, 8, 36, 48, 40, 24, 40, 24, 60, 8, 40, 32, 40, 8, 48, 24, 40, 48, 32, 0, 84, 32, 28, 28, 48, 32, 56, 24, 52, 28, 40, 28, 88]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 71 84 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 0; 0, 8, 0, 3; 3, 0, 10, 0; 0, 3, 0, 10]
    !![10, 0, -3, 0; 0, 10, 0, -3; -3, 0, 8, 0; 0, -3, 0, 8]
    !![1, 0, 3/8, 0; 0, 1, 0, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 71/8, 71/8] ![4, 4, 4, 4]
    [1, 0, 0, 0, 4, 4, 4, 0, 4, 8, 12, 8, 8, 0, 0, 4, 12, 8, 12, 8, 20, 16, 16, 8, 24, 8, 8, 12, 16, 8, 24, 16, 24, 16, 16, 16, 40, 8, 20, 16, 24, 8, 40, 20, 32, 28, 16, 24, 40, 16, 36, 24, 32, 16, 48, 24, 40, 20, 36, 24, 48, 24, 40, 48, 40, 32, 40, 16, 40, 32, 56, 0, 60, 28, 36, 40, 52, 48, 72, 36, 52, 36, 24, 24, 80]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 71 84 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 3, 4; 0, 8, 4, 3; 3, 4, 12, 3; 4, 3, 3, 12]
    !![12, 3, -3, -4; 3, 12, -4, -3; -3, -4, 8, 0; -4, -3, 0, 8]
    !![1, 0, 3/8, 1/2; 0, 1, 1/2, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 71/8, 71/8] ![5, 5, 4, 4]
    [1, 0, 0, 0, 4, 0, 8, 8, 4, 4, 0, 0, 8, 8, 16, 12, 12, 8, 4, 4, 12, 8, 8, 16, 28, 8, 16, 8, 24, 8, 36, 8, 20, 16, 16, 16, 40, 12, 12, 8, 28, 24, 32, 8, 24, 36, 24, 16, 32, 16, 32, 32, 48, 24, 48, 32, 32, 24, 32, 24, 56, 16, 24, 40, 44, 32, 48, 24, 40, 24, 48, 0, 60, 16, 44, 52, 52, 32, 56, 24, 80, 60, 56, 36, 56]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 71 84 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -2, 3; 0, 6, 3, -2; -2, 3, 14, -2; 3, -2, -2, 14]
    !![14, -2, 2, -3; -2, 14, -3, 2; 2, -3, 6, 0; -3, 2, 0, 6]
    !![1, 0, -1/3, 1/2; 0, 1, 1/2, -1/3; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 71/6, 71/6] ![5, 5, 3, 3]
    [1, 0, 0, 4, 0, 0, 4, 8, 8, 0, 0, 0, 16, 8, 16, 16, 12, 0, 16, 0, 4, 8, 8, 8, 16, 12, 24, 12, 24, 12, 32, 8, 24, 16, 16, 24, 24, 16, 16, 16, 40, 24, 16, 16, 32, 20, 40, 8, 40, 16, 20, 32, 32, 24, 28, 16, 40, 36, 20, 24, 68, 24, 24, 32, 48, 40, 56, 32, 40, 32, 64, 0, 76, 16, 48, 52, 40, 32, 40, 16, 80, 48, 64, 32, 72]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 71 84 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 1, 0; 0, 6, 0, 1; 1, 0, 12, 0; 0, 1, 0, 12]
    !![12, 0, -1, 0; 0, 12, 0, -1; -1, 0, 6, 0; 0, -1, 0, 6]
    !![1, 0, 1/6, 0; 0, 1, 0, 1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 71/6, 71/6] ![5, 5, 3, 3]
    [1, 0, 0, 4, 0, 0, 8, 0, 4, 8, 4, 8, 8, 8, 8, 8, 16, 0, 16, 8, 16, 0, 16, 8, 16, 4, 16, 12, 24, 4, 28, 8, 32, 24, 8, 32, 28, 24, 16, 24, 32, 16, 24, 16, 24, 20, 24, 8, 40, 16, 24, 24, 32, 24, 36, 16, 48, 44, 24, 16, 68, 32, 32, 32, 48, 32, 56, 24, 40, 24, 72, 0, 60, 16, 48, 44, 36, 32, 56, 32, 64, 40, 48, 40, 80]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 71 84 :=
  checkedPrimeGram <| checkedGram
    !![10, 2, 2, -5; 2, 10, 5, 0; 2, 5, 10, -2; -5, 0, -2, 10]
    !![10, -2, 0, 5; -2, 10, -5, -2; 0, -5, 10, 2; 5, -2, 2, 10]
    !![1, 1/5, 1/5, -1/2; 0, 1, 23/48, 5/48; 0, 0, 1, -1/5; 0, 0, 0, 1]
    ![10, 48/5, 355/48, 71/10] ![4, 4, 4, 4]
    [1, 0, 0, 0, 0, 12, 0, 0, 12, 0, 12, 0, 12, 0, 0, 12, 12, 0, 24, 0, 12, 24, 24, 0, 24, 24, 0, 12, 0, 24, 12, 24, 12, 0, 24, 24, 36, 0, 24, 24, 36, 0, 48, 36, 48, 12, 24, 24, 48, 0, 24, 24, 24, 24, 36, 0, 48, 12, 24, 24, 48, 24, 48, 48, 48, 48, 48, 24, 48, 48, 48, 0, 72, 36, 24, 48, 60, 48, 48, 36, 48, 36, 24, 0, 72]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 7 → CountedGram 71 84 := ![g0, g1, g2, g3, g4, g5, g6]

private noncomputable def family (i : Fin 6) : SH (Gamma0 71) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 6) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 6) (n : ℕ) (hn : n ≤ 84) :
    coeffLin 71 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 6) (Fin 6) ℤ :=
  !![2, 0, 2, 2, 2, 0; 0, 4, 0, 2, 2, 0; -2, -4, -2, -4, -2, -4; -2, -2, -4, -2, -4, -4; 2, 2, 2, 0, 0, 6; 0, 0, 0, 0, 2, 2]

private theorem sturm : (Gamma0 71).index ≤ 6 * 12 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 6, ∀ n : Fin (12 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 7 (q i) n = ∑ j : Fin 6, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 71 7 (family i) = ∑ j : Fin 6,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace71 : StrictTraceDelta 71 7 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]
  let leftInverse : Fin 1 → Fin 6 → Fin 6 → ℤ :=
    ![![![-1, 1, 0, 0, 0, 0], ![-2, 0, 3, 3, 1, 0], ![2, -1, -3, -2, -1, 0], ![2, -2, -1, -1, -1, -1], ![-2, 2, 2, 1, 1, 1], ![0, 0, -1, -1, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 71) (M := 71) (p := 7) (B := 84)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace71

end Paper60.SectionSeven.Brandt.Eight71
