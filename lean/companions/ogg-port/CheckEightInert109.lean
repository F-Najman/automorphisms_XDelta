import CheckEightInertBase

/-! # The common inert prime 2 at level 109

The lattice data at level 109 come from the Brandt module at 109.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight109

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 109) := ⟨by decide⟩

private def g0 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 28, 1; -1, -2, 1, 56]
    !![56, 1, 2, 1; 1, 28, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 109/4, 109/2] ![6, 4, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 4, 4, 0, 4, 4, 6, 12, 6, 8, 8, 4, 8, 4, 8, 2, 12, 12, 8, 8, 12, 4, 14, 8, 24, 12, 10, 8, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 8, -1, 2; 1, -1, 14, 0; 1, 2, 0, 28]
    !![28, 0, -2, -1; 0, 14, 1, -1; -2, 1, 8, 0; -1, -1, 0, 4]
    !![1, 0, 1/4, 1/4; 0, 1, -1/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 109/8, 109/4] ![4, 3, 2, 1]
    [1, 0, 2, 0, 2, 0, 4, 2, 4, 0, 4, 2, 6, 6, 2, 4, 6, 6, 8, 2, 6, 10, 14, 6, 16, 8, 12, 6, 14, 8, 18, 10, 8, 10, 14, 14, 18, 4, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 0, -1; -3, 8, -1, 0; 0, -1, 16, 6; -1, 0, 6, 16]
    !![16, 6, 0, 1; 6, 16, 1, 0; 0, 1, 8, -3; 1, 0, -3, 8]
    !![1, -3/8, 0, -1/8; 0, 1, -8/55, -3/55; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 55/8, 872/55, 109/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 2, 0, 0, 4, 0, 2, 6, 12, 8, 8, 8, 4, 0, 4, 2, 10, 4, 6, 10, 16, 10, 12, 4, 8, 2, 12, 8, 12, 20, 16, 8, 28, 0, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 1, -1; -1, 10, -3, 1; 1, -3, 12, 1; -1, 1, 1, 14]
    !![14, 1, -1, 1; 1, 12, 3, -1; -1, 3, 10, -1; 1, -1, -1, 8]
    !![1, -1/8, 1/8, -1/8; 0, 1, -23/79, 7/79; 0, 0, 1, 1/8; 0, 0, 0, 1]
    ![8, 79/8, 872/79, 109/8] ![3, 2, 2, 2]
    [1, 0, 0, 0, 2, 2, 2, 2, 4, 2, 4, 4, 8, 4, 6, 6, 6, 2, 8, 4, 10, 6, 6, 6, 14, 8, 10, 8, 12, 6, 16, 8, 14, 12, 10, 10, 24, 6, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![6, 1, 0, 3; 1, 10, -3, 1; 0, -3, 12, -2; 3, 1, -2, 20]
    !![20, -2, -1, -3; -2, 12, 3, 0; -1, 3, 10, 1; -3, 0, 1, 6]
    !![1, 1/6, 0, 1/2; 0, 1, -18/59, 3/59; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![6, 59/6, 654/59, 109/6] ![3, 2, 2, 2]
    [1, 0, 0, 2, 0, 2, 2, 2, 2, 6, 6, 0, 4, 0, 8, 6, 10, 2, 12, 6, 12, 8, 6, 4, 12, 6, 4, 12, 14, 6, 16, 4, 20, 10, 8, 8, 20, 18, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 0, -1; 0, 16, 5, -7; 0, 5, 22, -9; -1, -7, -9, 24]
    !![56, 1, 1, 3; 1, 8, -1, 2; 1, -1, 6, 2; 3, 2, 2, 6]
    !![1, 0, 0, -1/2; 0, 1, 5/16, -7/16; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![2, 16, 327/16, 109/6] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 0, 2, 12, 4, 10, 12, 6, 4, 8, 4, 12, 0, 4, 4, 14, 10, 12, 8, 8, 4, 16, 0, 18, 22, 16, 0, 18, 4, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![6, 1, -2, -1; 1, 8, -1, 0; -2, -1, 10, -2; -1, 0, -2, 28]
    !![20, -2, 4, 1; -2, 14, 1, 0; 4, 1, 12, 1; 1, 0, 1, 4]
    !![1, 1/6, -1/3, -1/6; 0, 1, -4/47, 1/47; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![6, 47/6, 436/47, 109/4] ![3, 3, 2, 1]
    [1, 0, 0, 2, 2, 2, 4, 0, 4, 0, 8, 0, 4, 2, 4, 0, 8, 6, 10, 6, 4, 14, 14, 10, 10, 4, 10, 12, 18, 2, 14, 12, 12, 8, 10, 14, 20, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![8, 4, -1, 1; 4, 14, 5, -2; -1, 5, 14, 1; 1, -2, 1, 12]
    !![18, -7, 4, -3; -7, 12, -5, 3; 4, -5, 10, -2; -3, 3, -2, 10]
    !![1, 1/2, -1/8, 1/8; 0, 1, 11/24, -5/24; 0, 0, 1, 1/5; 0, 0, 0, 1]
    ![8, 12, 545/48, 109/10] ![3, 2, 2, 2]
    [1, 0, 0, 0, 2, 0, 2, 6, 2, 4, 6, 4, 6, 0, 4, 8, 6, 2, 12, 2, 10, 2, 6, 4, 16, 12, 12, 6, 10, 12, 20, 6, 20, 6, 6, 10, 18, 10, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 109 38 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 0, -1; 1, 6, -1, 0; 0, -1, 20, -10; -1, 0, -10, 60]
    !![60, -10, 0, 1; -10, 20, 1, 0; 0, 1, 6, 1; 1, 0, 1, 2]
    !![1, 1/2, 0, -1/2; 0, 1, -2/11, 1/11; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![2, 11/2, 218/11, 109/2] ![6, 3, 2, 1]
    [1, 2, 0, 4, 2, 4, 0, 0, 0, 6, 2, 6, 8, 0, 12, 8, 6, 0, 4, 6, 12, 0, 0, 10, 8, 6, 8, 12, 4, 0, 8, 4, 24, 16, 16, 8, 22, 12, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 9 → CountedGram 109 38 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8]

private noncomputable def family (i : Fin 8) : SH (Gamma0 109) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 8) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 8) (n : ℕ) (hn : n ≤ 38) :
    coeffLin 109 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 8) (Fin 8) ℤ :=
  !![-2, 0, -1, -2, 1, -2, -1, 2; 1, -1, 0, -1, -1, 0, 0, -3; 1, 2, 1, 3, 1, 4, 2, 2; 0, 0, 1, 1, 1, 1, 2, 0; 0, 0, 0, 0, 0, -1, 0, 0; 0, 0, 0, 0, -1, -1, -1, 0; 0, 0, 0, 0, 0, -1, -1, 0; 0, 0, 0, 0, 0, 0, 0, 1]

private theorem sturm : (Gamma0 109).index ≤ 6 * 19 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 8, ∀ n : Fin (19 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 8, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 109 2 (family i) = ∑ j : Fin 8,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace109 : StrictTraceDelta 109 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8]
  let leftInverse : Fin 1 → Fin 8 → Fin 8 → ℤ :=
    ![![![-6, 8, -10, 2, 4, 6, -4, -12], ![-9, 2, 5, 3, -4, -6, -1, 2], ![21, 2, 5, -7, 6, -6, 9, 22], ![-9, 2, 5, -7, -4, -6, -1, 2], ![3, -4, -5, -1, -2, 2, -3, -4], ![-5, -10, -5, 5, 0, 10, -5, -10], ![-2, -4, 0, 4, -2, 2, 2, -4], ![1, 2, -5, 3, 6, 4, -1, -8]]]
  exact fixedTrace_of_degeneracy_scaled (N := 109) (M := 109) (p := 2) (B := 38)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 20)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace109

end Paper60.SectionSeven.Brandt.Eight109
