import CheckEightInertBase

/-! # The common inert prime 2 at level 137

The lattice data at level 137 come from the Brandt module at 137.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight137

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 137) := ⟨by decide⟩

private def g0 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 1, 1; 1, 2, 0, 1; 1, 0, 92, 46; 1, 1, 46, 92]
    !![92, -46, -1, 0; -46, 92, 1, -1; -1, 1, 2, -1; 0, -1, -1, 2]
    !![1, 1/2, 1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 3/2, 274/3, 137/2] ![7, 7, 1, 1]
    [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 0, 0, 6, 0, 0, 12, 0, 12, 0, 0, 0, 6, 0, 6, 12, 0, 0, 12, 0, 0, 0, 0, 6, 12, 0, 12, 0, 0, 0, 12, 0, 0, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 0, -1; 2, 4, 1, -1; 0, 1, 46, -23; -1, -1, -23, 46]
    !![46, -23, 1, 1; -23, 46, -1, 0; 1, -1, 4, 2; 1, 0, 2, 4]
    !![1, 1/2, 0, -1/4; 0, 1, 1/3, -1/6; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 3, 137/3, 137/4] ![5, 5, 1, 1]
    [1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 0, 6, 0, 0, 0, 0, 6, 18, 12, 24, 6, 12, 12, 12, 18, 6, 12, 12, 12, 12, 0, 36, 12, 12, 12, 12, 6, 12, 24, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![8, 4, 3, 2; 4, 8, 1, 3; 3, 1, 24, 12; 2, 3, 12, 24]
    !![24, -12, -3, 1; -12, 24, 2, -3; -3, 2, 8, -4; 1, -3, -4, 8]
    !![1, 1/2, 3/8, 1/4; 0, 1, -1/12, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![8, 6, 137/6, 137/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 6, 0, 0, 0, 0, 0, 0, 0, 12, 6, 6, 6, 6, 6, 6, 12, 6, 0, 6, 6, 6, 6, 6, 0, 18, 6, 6, 0, 12, 12, 6, 12, 18, 6, 0, 18, 12, 6, 18, 6, 12, 24, 6]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![16, 8, 1, -2; 8, 16, 3, 1; 1, 3, 12, 6; -2, 1, 6, 12]
    !![12, -6, -1, 3; -6, 12, -2, -1; -1, -2, 16, -8; 3, -1, -8, 16]
    !![1, 1/2, 1/16, -1/8; 0, 1, 5/24, 1/6; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![16, 12, 137/12, 137/16] ![2, 2, 3, 3]
    [1, 0, 0, 0, 0, 0, 6, 0, 6, 0, 0, 6, 6, 6, 0, 6, 6, 6, 6, 0, 0, 6, 6, 0, 12, 12, 12, 6, 6, 6, 12, 12, 12, 6, 18, 6, 18, 0, 12, 6, 18, 0, 30, 12, 12, 12, 6]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![16, 8, 5, 6; 8, 16, -1, 5; 5, -1, 14, 7; 6, 5, 7, 14]
    !![14, -7, -5, -1; -7, 14, 6, -5; -5, 6, 16, -8; -1, -5, -8, 16]
    !![1, 1/2, 5/16, 3/8; 0, 1, -7/24, 1/6; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![16, 12, 137/12, 137/16] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 6, 6, 6, 6, 0, 0, 0, 6, 0, 6, 0, 6, 0, 12, 12, 6, 0, 18, 6, 6, 18, 6, 6, 12, 6, 6, 6, 6, 6, 12, 6, 18, 6, 18, 12, 12, 0, 18, 6, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![10, -5, 4, 1; -5, 10, -1, 3; 4, -1, 20, 10; 1, 3, 10, 20]
    !![20, 10, -3, -1; 10, 20, 1, -4; -3, 1, 10, -5; -1, -4, -5, 10]
    !![1, -1/2, 2/5, 1/10; 0, 1, 2/15, 7/15; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 15/2, 274/15, 137/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 6, 0, 0, 0, 0, 6, 6, 6, 0, 6, 6, 6, 0, 12, 6, 12, 0, 6, 6, 6, 0, 0, 6, 12, 0, 18, 0, 12, 12, 6, 18, 24, 12, 6, 12, 24, 6, 12, 12, 12, 12, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![6, -3, 3, 2; -3, 6, -2, 1; 3, -2, 32, 16; 2, 1, 16, 32]
    !![32, 16, -1, -2; 16, 32, 2, -3; -1, 2, 6, -3; -2, -3, -3, 6]
    !![1, -1/2, 1/2, 1/3; 0, 1, -1/9, 4/9; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![6, 9/2, 274/9, 137/6] ![4, 4, 2, 2]
    [1, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 0, 6, 0, 0, 0, 12, 6, 6, 0, 12, 24, 12, 0, 12, 0, 12, 6, 0, 12, 24, 0, 12, 0, 18, 0, 6, 18, 0, 12, 12, 0, 12, 0, 24, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![12, -6, -5, 5; -6, 12, 0, -5; -5, 0, 18, -9; 5, -5, -9, 18]
    !![18, 9, 5, 0; 9, 18, 5, 5; 5, 5, 12, 6; 0, 5, 6, 12]
    !![1, -1/2, -5/12, 5/12; 0, 1, -5/18, -5/18; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![12, 9, 137/9, 137/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 6, 0, 0, 6, 12, 0, 0, 0, 0, 12, 0, 6, 6, 0, 12, 0, 12, 18, 6, 0, 0, 6, 12, 0, 12, 6, 24, 12, 6, 0, 18, 6, 12, 0, 12, 24, 24, 18, 24, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 0, -1; 1, 18, -3, 0; 0, -3, 24, -4; -1, 0, -4, 24]
    !![72, -4, 0, 3; -4, 8, 1, 0; 0, 1, 6, 1; 3, 0, 1, 6]
    !![1, 1/2, 0, -1/2; 0, 1, -6/35, 1/35; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![2, 35/2, 822/35, 137/6] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 6, 0, 4, 6, 4, 4, 4, 6, 0, 8, 0, 10, 14, 8, 0, 16, 6, 10, 4, 8, 8, 20, 2, 12, 2, 8, 10, 14, 12, 4, 8, 14, 6, 16, 0, 12, 8, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, -1, -2; -1, 8, -1, 2; -1, -1, 12, 3; -2, 2, 3, 36]
    !![24, 3, 2, 1; 3, 18, 2, -1; 2, 2, 12, -1; 1, -1, -1, 4]
    !![1, -1/6, -1/6, -1/3; 0, 1, -7/47, 10/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 548/47, 137/4] ![4, 3, 2, 1]
    [1, 0, 0, 2, 2, 0, 4, 0, 4, 2, 4, 2, 2, 0, 8, 0, 4, 4, 4, 2, 8, 4, 4, 8, 12, 10, 12, 6, 6, 4, 16, 8, 12, 12, 14, 8, 16, 4, 18, 10, 8, 4, 16, 12, 16, 20, 10]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 1, -3; -3, 10, 4, 0; 1, 4, 10, 1; -3, 0, 1, 36]
    !![22, 9, -6, 2; 9, 20, -9, 1; -6, -9, 18, -1; 2, 1, -1, 4]
    !![1, -3/8, 1/8, -3/8; 0, 1, 35/71, -9/71; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![8, 71/8, 548/71, 137/4] ![3, 3, 3, 1]
    [1, 0, 0, 0, 2, 4, 6, 0, 2, 0, 2, 0, 2, 0, 8, 2, 6, 4, 4, 6, 10, 2, 6, 10, 8, 6, 8, 8, 8, 2, 16, 2, 12, 16, 14, 4, 24, 2, 18, 16, 12, 6, 8, 14, 16, 22, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 137 46 :=
  checkedPrimeGram <| checkedGram
    !![6, -2, -1, -2; -2, 14, -5, -1; -1, -5, 16, 1; -2, -1, 1, 18]
    !![26, 5, 3, 3; 5, 12, 4, 1; 3, 4, 10, 0; 3, 1, 0, 8]
    !![1, -1/3, -1/6, -1/3; 0, 1, -2/5, -1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 40/3, 137/10, 137/8] ![4, 2, 2, 2]
    [1, 0, 0, 2, 0, 0, 0, 2, 4, 2, 8, 0, 6, 0, 4, 4, 6, 6, 8, 6, 8, 4, 6, 4, 8, 2, 4, 10, 12, 8, 10, 4, 10, 12, 6, 12, 14, 6, 8, 8, 16, 8, 20, 8, 22, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 12 → CountedGram 137 46 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]

private noncomputable def family (i : Fin 11) : SH (Gamma0 137) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 11) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 11) (n : ℕ) (hn : n ≤ 46) :
    coeffLin 137 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-9, -6, -9, -9, -9, -9, -9, -6, -8, -8, -9; 6, 0, 3, 3, 0, 0, 0, 2, 3, 2, 1; 0, 3, 3, 0, 0, 6, 0, 3, 3, 2, 1; 0, 3, 0, 3, 3, 0, 0, 2, 2, 1, 3; 0, 0, 0, 3, 3, 0, 6, 2, 2, 3, 2; 0, 0, 3, 0, 0, 0, 3, 1, 2, 1, 1; 0, 0, 0, 0, 3, 3, 0, 2, 1, 1, 1; 0, 0, 0, 0, 0, 0, 0, 0, -3, -3, 0; 0, 0, 0, 0, 0, 0, 0, -3, -3, 0, 0; 0, 0, 0, 0, 0, 0, 0, -3, 0, -3, 3; 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, -3]

private theorem sturm : (Gamma0 137).index ≤ 6 * 23 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 11, ∀ n : Fin (23 + 1),
    ((3 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 11, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 137 2 (family i) = ∑ j : Fin 11,
      ((A j i : ℂ) / ((3 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace137 : StrictTraceDelta 137 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 11 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let leftInverse : Fin 1 → Fin 11 → Fin 11 → ℤ :=
    ![![![0, 160, 0, 0, 0, 0, 0, 0, 0, 0, 0], ![-225, 17, -46, 53, -106, -10, 86, -114, -61, -18, 17], ![-90, -102, -44, -158, -164, 60, 124, -116, -114, -52, 58], ![-225, 17, -46, 53, 54, -10, 86, 46, 99, -18, 17], ![-130, 98, 36, 42, 76, -20, 44, -36, 6, 28, 98], ![-175, -1, 78, -69, -22, 10, 42, -78, 13, -46, -1], ![-105, 25, -30, -35, -90, 70, 70, -130, -5, 30, 25], ![330, -42, -84, -18, 36, -60, -156, 84, 66, -12, -42], ![0, 96, 192, 384, 192, 0, -192, 288, 192, 96, 96], ![195, -147, -54, -63, 126, 30, -66, 54, -9, -42, -147], ![375, -135, -30, -195, -90, -90, -90, 30, -165, 30, -135]]]
  exact fixedTrace_of_degeneracy_scaled (N := 137) (M := 137) (p := 2) (B := 46)
    (by decide) (by decide) family q coeff_family A (d := 3) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 960)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace137

end Paper60.SectionSeven.Brandt.Eight137
