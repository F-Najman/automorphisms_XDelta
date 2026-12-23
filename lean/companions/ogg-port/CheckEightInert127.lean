import CheckEightInertBase

/-! # The common inert prime 3 at level 127

The lattice data at level 127 come from the Brandt module at 127.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight127

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 127) := ⟨by decide⟩

private def g0 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 64, 0; 0, 1, 0, 64]
    !![64, 0, -1, 0; 0, 64, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 127/2, 127/2] ![8, 8, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0, 12, 16, 16, 16, 20, 8, 24, 16, 8, 24, 16, 16, 8, 24, 0, 16, 32, 4, 28, 0, 16, 40, 16, 0, 16, 16, 8, 16, 16, 24, 8, 32, 20, 16, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, -1, 0; 0, 4, 0, -1; -1, 0, 32, 0; 0, -1, 0, 32]
    !![32, 0, 1, 0; 0, 32, 0, 1; 1, 0, 4, 0; 0, 1, 0, 4]
    !![1, 0, -1/4, 0; 0, 1, 0, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 127/4, 127/4] ![5, 5, 2, 2]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 8, 4, 12, 12, 8, 8, 4, 0, 16, 8, 12, 8, 8, 0, 8, 4, 8, 16, 28, 16, 12, 12, 12, 24, 16, 8, 8, 8, 16, 16, 8, 8, 24, 16, 20, 8, 24, 16, 24, 8, 8, 8, 16, 8, 16, 12, 12, 32, 12, 0, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -1, 0; 0, 8, 0, -1; -1, 0, 16, 0; 0, -1, 0, 16]
    !![16, 0, 1, 0; 0, 16, 0, 1; 1, 0, 8, 0; 0, 1, 0, 8]
    !![1, 0, -1/8, 0; 0, 1, 0, -1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 127/8, 127/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 8, 8, 0, 8, 8, 8, 8, 0, 16, 0, 16, 8, 0, 8, 16, 0, 8, 8, 12, 8, 12, 8, 20, 8, 16, 4, 24, 8, 16, 24, 8, 20, 24, 24, 8, 16, 32, 0, 24, 16, 16, 16, 24, 0, 40, 0, 12, 24, 16, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -1, -4; 0, 8, -4, -1; -1, -4, 18, 1; -4, -1, 1, 18]
    !![18, 1, 1, 4; 1, 18, 4, 1; 1, 4, 8, 0; 4, 1, 0, 8]
    !![1, 0, -1/8, -1/2; 0, 1, -1/2, -1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 127/8, 127/8] ![4, 4, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 8, 0, 0, 8, 0, 8, 0, 4, 12, 8, 4, 16, 0, 8, 8, 8, 8, 0, 16, 8, 0, 0, 12, 8, 8, 12, 8, 20, 4, 20, 8, 24, 0, 24, 8, 12, 24, 16, 16, 24, 16, 16, 24, 20, 0, 24, 8, 24, 16, 8, 0, 40, 4, 20, 16, 16, 8, 40]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![12, 4, 1, 0; 4, 12, 0, -1; 1, 0, 12, 4; 0, -1, 4, 12]
    !![12, -4, -1, 0; -4, 12, 0, 1; -1, 0, 12, -4; 0, 1, -4, 12]
    !![1, 1/3, 1/12, 0; 0, 1, -1/32, -3/32; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![12, 32/3, 381/32, 127/12] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 8, 0, 4, 0, 0, 4, 8, 12, 0, 8, 8, 0, 0, 0, 0, 8, 12, 8, 8, 0, 12, 8, 8, 16, 32, 8, 16, 0, 8, 8, 8, 0, 16, 0, 16, 12, 24, 16, 24, 8, 8, 4, 24, 8, 8, 8, 24, 16, 24, 24, 16, 24, 24, 8, 40, 8, 8, 24, 32, 32, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 2, 1; 0, 6, -1, 2; 2, -1, 22, 0; 1, 2, 0, 22]
    !![22, 0, -2, -1; 0, 22, 1, -2; -2, 1, 6, 0; -1, -2, 0, 6]
    !![1, 0, 1/3, 1/6; 0, 1, -1/6, 1/3; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 127/6, 127/6] ![4, 4, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 4, 8, 4, 4, 12, 8, 0, 4, 4, 4, 8, 12, 4, 12, 4, 16, 8, 8, 8, 20, 4, 20, 4, 4, 4, 16, 4, 8, 8, 12, 8, 24, 8, 20, 4, 20, 0, 16, 12, 8, 24, 24, 12, 24, 20, 24, 8, 28, 20, 44, 12, 20, 12, 28, 28, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![12, -5, 0, -4; -5, 14, -4, 0; 0, -4, 12, 5; -4, 0, 5, 14]
    !![14, 5, 0, 4; 5, 12, 4, 0; 0, 4, 14, -5; 4, 0, -5, 12]
    !![1, -5/12, 0, -1/3; 0, 1, -48/143, -20/143; 0, 0, 1, 5/12; 0, 0, 0, 1]
    ![12, 143/12, 1524/143, 127/12] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 4, 4, 4, 4, 4, 4, 4, 0, 4, 0, 4, 4, 12, 4, 8, 8, 4, 8, 12, 4, 4, 8, 16, 4, 16, 8, 8, 12, 12, 12, 16, 8, 8, 4, 24, 8, 12, 4, 16, 12, 16, 12, 24, 8, 24, 12, 16, 8, 28, 16, 28, 24, 12, 4, 28, 12, 24, 20, 32, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 2, 3; 0, 10, -3, 2; 2, -3, 14, 0; 3, 2, 0, 14]
    !![14, 0, -2, -3; 0, 14, 3, -2; -2, 3, 10, 0; -3, -2, 0, 10]
    !![1, 0, 1/5, 3/10; 0, 1, -3/10, 1/5; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 127/10, 127/10] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 4, 0, 4, 0, 4, 8, 0, 4, 0, 12, 4, 4, 0, 12, 0, 12, 4, 4, 4, 12, 12, 0, 4, 20, 4, 8, 8, 12, 12, 4, 8, 28, 12, 4, 20, 16, 8, 16, 8, 12, 20, 16, 8, 28, 4, 28, 8, 4, 8, 16, 8, 32, 12, 12, 24, 24, 20, 24, 16, 24, 12, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 0, 1; 1, 16, -5, -6; 0, -5, 18, -2; 1, -6, -2, 36]
    !![68, -6, -2, -3; -6, 10, 3, 2; -2, 3, 8, 1; -3, 2, 1, 4]
    !![1, 1/2, 0, 1/2; 0, 1, -10/31, -13/31; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![2, 31/2, 508/31, 127/4] ![8, 3, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 4, 4, 8, 0, 4, 4, 8, 0, 2, 0, 12, 2, 12, 2, 8, 4, 12, 14, 0, 4, 12, 4, 10, 14, 10, 8, 16, 18, 20, 12, 14, 16, 12, 10, 20, 0, 10, 24, 12, 10, 24, 6, 18, 12, 12, 8, 24, 12, 20, 16, 8, 12, 26, 8, 10, 24, 30, 4, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![4, -1, 1, 1; -1, 12, 4, 1; 1, 4, 18, -2; 1, 1, -2, 22]
    !![34, 4, -3, -2; 4, 12, -3, -1; -3, -3, 8, 1; -2, -1, 1, 6]
    !![1, -1/4, 1/4, 1/4; 0, 1, 17/47, 5/47; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![4, 47/4, 762/47, 127/6] ![5, 3, 2, 2]
    [1, 0, 2, 0, 0, 0, 2, 2, 2, 4, 2, 6, 6, 0, 2, 6, 6, 2, 10, 6, 8, 10, 6, 4, 14, 4, 8, 8, 12, 2, 16, 4, 14, 6, 8, 10, 14, 10, 10, 10, 24, 4, 14, 6, 16, 6, 12, 14, 24, 10, 20, 22, 24, 12, 26, 8, 26, 16, 18, 6, 26, 20, 24, 18, 26, 20, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 127 66 :=
  checkedPrimeGram <| checkedGram
    !![6, 1, 3, 0; 1, 12, 2, -5; 3, 2, 16, -6; 0, -5, -6, 20]
    !![24, -2, -5, -2; -2, 12, 0, 3; -5, 0, 10, 3; -2, 3, 3, 8]
    !![1, 1/6, 1/2, 0; 0, 1, 9/71, -30/71; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![6, 71/6, 1016/71, 127/8] ![4, 3, 3, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 6, 0, 4, 2, 8, 8, 6, 6, 4, 2, 4, 2, 6, 6, 8, 6, 10, 8, 6, 4, 8, 8, 20, 8, 14, 6, 8, 10, 18, 10, 14, 8, 10, 12, 22, 4, 22, 18, 10, 6, 24, 14, 6, 8, 26, 2, 28, 22, 20, 16, 26, 14, 38, 4, 12, 22, 28, 14, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 11 → CountedGram 127 66 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10]

private noncomputable def family (i : Fin 10) : SH (Gamma0 127) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 10) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 10) (n : ℕ) (hn : n ≤ 66) :
    coeffLin 127 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 10) (Fin 10) ℤ :=
  !![0, 0, 0, 4, 0, 2, 0, 1, 2, 1; 0, 4, 0, 0, 0, 0, 2, 0, 0, 2; 0, 0, 4, 0, 2, 0, 0, 1, 1, 0; 4, 0, 0, 0, 0, 0, 2, 0, 1, 1; -8, -8, -4, -8, -8, -6, -6, -4, -6, -7; 4, 0, 0, 0, 2, 4, 0, 2, 6, 0; 0, 4, 0, 4, 2, 0, 2, 0, 1, 3; 0, 0, 0, 0, 0, 0, 0, 0, -2, 2; 0, 0, 0, 0, 0, 0, 0, -2, -4, 0; 0, 0, 0, 0, 0, 0, 0, 2, 0, -2]

private theorem sturm : (Gamma0 127).index ≤ 6 * 22 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 10, ∀ n : Fin (22 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 10, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 127 3 (family i) = ∑ j : Fin 10,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace127 : StrictTraceDelta 127 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 10 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
  let leftInverse : Fin 1 → Fin 10 → Fin 10 → ℤ :=
    ![![![-40, 22, 8, 28, -8, 12, -2, -4, -2, 16], ![38, -18, -25, 14, -4, -23, 28, -2, -30, -21], ![-56, -4, 17, 16, 12, 11, -26, 6, 32, 5], ![-22, -14, -42, -2, 13, 24, -33, -8, -4, 3], ![32, -6, 40, 24, -11, 2, 19, -20, -10, -7], ![26, 6, 47, 34, -18, 27, 68, 20, 10, 7], ![-44, -28, -26, -4, 26, -10, -8, -16, -8, 6], ![72, -28, -26, -4, -32, -10, -8, -16, -8, 6], ![36, 44, -42, -60, -16, -34, -4, -8, -4, -26], ![-64, 12, 36, -48, 22, -4, -38, 40, 20, 14]]]
  exact fixedTrace_of_degeneracy_scaled (N := 127) (M := 127) (p := 3) (B := 66)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 232)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace127

end Paper60.SectionSeven.Brandt.Eight127
