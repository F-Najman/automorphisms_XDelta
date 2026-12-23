import CheckEightInertBase

/-! # The common inert prime 2 at level 139

The lattice data at level 139 come from the Brandt module at 139.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight139

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 139) := ⟨by decide⟩

private def g0 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 70, 0; 0, 1, 0, 70]
    !![70, 0, -1, 0; 0, 70, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 139/2, 139/2] ![6, 6, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 8, 4, 0, 8, 0, 0, 0, 0, 12, 8, 0, 0, 8, 0, 0, 4, 0, 8, 8, 20, 16, 16, 16, 8, 32, 16, 0, 16, 24, 16, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 36, 1; 2, 1, 1, 36]
    !![36, 1, -1, -2; 1, 36, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 139/4, 139/4] ![4, 4, 1, 1]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 0, 8, 0, 0, 0, 0, 0, 4, 0, 12, 8, 8, 8, 8, 8, 8, 8, 8, 0, 16, 0, 8, 8, 12, 16, 8, 4, 20, 12, 8, 16, 16, 12, 16, 16, 8, 24, 16, 4, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, 1, -2; 0, 8, 2, 1; 1, 2, 18, 0; -2, 1, 0, 18]
    !![18, 0, -1, 2; 0, 18, -2, -1; -1, -2, 8, 0; 2, -1, 0, 8]
    !![1, 0, 1/8, -1/4; 0, 1, 1/4, 1/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 139/8, 139/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 0, 0, 0, 4, 4, 0, 4, 4, 0, 8, 4, 8, 0, 8, 4, 12, 8, 4, 8, 8, 8, 4, 4, 8, 12, 4, 4, 12, 12, 4, 4, 16, 4, 8, 12, 12, 0, 20, 12, 20, 20, 20, 4, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![14, -7, 0, 6; -7, 16, 6, 0; 0, 6, 14, 7; 6, 0, 7, 16]
    !![16, 7, 0, -6; 7, 14, -6, 0; 0, -6, 16, -7; -6, 0, -7, 14]
    !![1, -1/2, 0, 3/7; 0, 1, 12/25, 6/25; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![14, 25/2, 278/25, 139/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 4, 8, 8, 4, 0, 0, 0, 4, 0, 8, 0, 8, 0, 4, 8, 12, 8, 16, 4, 4, 16, 12, 12, 8, 0, 8, 0, 0, 16, 16, 0, 8, 8, 28, 0, 16, 8, 12, 24, 16, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![12, 5, 0, 2; 5, 14, 2, 0; 0, 2, 12, -5; 2, 0, -5, 14]
    !![14, -5, 0, -2; -5, 12, -2, 0; 0, -2, 14, 5; -2, 0, 5, 12]
    !![1, 5/12, 0, 1/6; 0, 1, 24/143, -10/143; 0, 0, 1, -5/12; 0, 0, 0, 1]
    ![12, 143/12, 1668/143, 139/12] ![3, 2, 3, 2]
    [1, 0, 0, 0, 0, 0, 4, 4, 4, 0, 0, 4, 8, 4, 4, 4, 8, 4, 4, 0, 0, 4, 8, 4, 12, 4, 8, 12, 8, 8, 20, 4, 12, 8, 12, 16, 12, 0, 8, 4, 16, 12, 16, 8, 12, 8, 16, 4, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -1, -2; 0, 6, 2, -1; -1, 2, 24, 0; -2, -1, 0, 24]
    !![24, 0, 1, 2; 0, 24, -2, 1; 1, -2, 6, 0; 2, 1, 0, 6]
    !![1, 0, -1/6, -1/3; 0, 1, 1/3, -1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 139/6, 139/6] ![4, 4, 2, 2]
    [1, 0, 0, 4, 0, 0, 4, 0, 0, 0, 0, 0, 8, 4, 4, 12, 4, 8, 0, 4, 4, 4, 8, 4, 16, 0, 12, 12, 12, 0, 24, 4, 12, 4, 20, 4, 4, 8, 12, 8, 8, 4, 16, 8, 20, 4, 8, 16, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 0, 1; 0, 10, -1, 0; 0, -1, 14, 0; 1, 0, 0, 14]
    !![14, 0, 0, -1; 0, 14, 1, 0; 0, 1, 10, 0; -1, 0, 0, 10]
    !![1, 0, 0, 1/10; 0, 1, -1/10, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 139/10, 139/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 4, 0, 0, 4, 4, 8, 4, 4, 0, 8, 0, 16, 0, 12, 0, 4, 0, 8, 12, 4, 8, 4, 4, 8, 12, 8, 16, 8, 12, 24, 0, 16, 8, 20, 8, 24, 0, 12, 12, 8, 0, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![10, 0, 5, 4; 0, 10, -4, -5; 5, -4, 18, 4; 4, -5, 4, 18]
    !![18, -4, -5, -4; -4, 18, 4, 5; -5, 4, 10, 0; -4, 5, 0, 10]
    !![1, 0, 1/2, 2/5; 0, 1, -2/5, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![10, 10, 139/10, 139/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 0, 0, 8, 12, 0, 0, 0, 4, 0, 0, 0, 16, 8, 20, 8, 4, 0, 8, 8, 4, 0, 12, 0, 0, 12, 8, 8, 0, 4, 32, 16, 16, 16, 28, 0, 16, 0, 12, 20, 0, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, 1; 0, 22, 10, 7; -1, 10, 24, 9; 1, 7, 9, 28]
    !![74, -1, 5, -4; -1, 8, -3, -1; 5, -3, 8, -2; -4, -1, -2, 6]
    !![1, 0, -1/2, 1/2; 0, 1, 5/11, 7/22; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![2, 22, 417/22, 139/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 0, 2, 8, 4, 8, 8, 8, 4, 8, 4, 16, 0, 0, 0, 10, 14, 4, 4, 4, 2, 10, 4, 12, 16, 12, 6, 14, 0, 18, 16, 8, 4, 20, 4, 22, 14, 16, 10, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, -1, 0; -1, 8, 0, -2; -1, 0, 12, 3; 0, -2, 3, 36]
    !![24, 3, 2, 0; 3, 18, 0, 1; 2, 0, 12, -1; 0, 1, -1, 4]
    !![1, -1/6, -1/6, 0; 0, 1, -1/47, -12/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 556/47, 139/4] ![4, 3, 2, 1]
    [1, 0, 0, 2, 2, 0, 4, 0, 4, 0, 6, 2, 2, 4, 2, 2, 4, 2, 6, 0, 4, 8, 12, 4, 10, 4, 10, 6, 16, 6, 14, 8, 10, 4, 12, 12, 14, 14, 10, 8, 12, 10, 16, 14, 6, 18, 12, 12, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![6, 1, 0, -1; 1, 12, 2, 5; 0, 2, 16, -5; -1, 5, -5, 22]
    !![24, -3, 1, 2; -3, 14, -3, -4; 1, -3, 10, 3; 2, -4, 3, 8]
    !![1, 1/6, 0, -1/6; 0, 1, 12/71, 31/71; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![6, 71/6, 1112/71, 139/8] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 0, 4, 0, 2, 6, 6, 6, 6, 2, 8, 2, 6, 0, 10, 4, 4, 0, 10, 12, 6, 6, 10, 6, 14, 6, 6, 8, 10, 16, 18, 4, 8, 8, 8, 6, 20, 10, 16, 16, 16, 10, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 139 48 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 0, 0; 1, 6, 2, -1; 0, 2, 26, -13; 0, -1, -13, 76]
    !![76, -13, 1, 0; -13, 26, -2, 0; 1, -2, 6, 1; 0, 0, 1, 2]
    !![1, 1/2, 0, 0; 0, 1, 4/11, -2/11; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![2, 11/2, 278/11, 139/2] ![7, 4, 2, 1]
    [1, 2, 0, 4, 2, 4, 0, 0, 0, 6, 0, 2, 4, 2, 8, 8, 6, 4, 4, 0, 14, 4, 4, 4, 8, 6, 4, 8, 2, 12, 4, 4, 8, 4, 8, 0, 10, 8, 16, 8, 8, 0, 24, 0, 26, 16, 12, 16, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 12 → CountedGram 139 48 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11]

private noncomputable def family (i : Fin 11) : SH (Gamma0 139) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 11) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 11) (n : ℕ) (hn : n ≤ 48) :
    coeffLin 139 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 11) (Fin 11) ℤ :=
  !![-4, -2, -4, -4, -4, -4, -4, -1, -4, -4, 0; 4, 0, 4, 2, 0, 0, 0, -2, 3, 1, -4; 0, 2, 0, 0, -2, 0, 0, 1, -1, 0, -1; 0, 2, 0, 2, 6, 4, 0, 5, 2, 3, 8; 0, 0, 0, 2, 2, 0, 0, 1, 2, 1, -2; 0, 0, 2, 0, -2, -2, 2, -2, 0, 0, -3; 0, 0, 0, 0, 2, 4, 4, 2, 1, 1, 3; 0, 0, 0, 0, 0, 0, 0, 0, -2, 0, 0; 0, 0, 0, 0, 0, 0, 0, -2, -2, 2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2]

private theorem sturm : (Gamma0 139).index ≤ 6 * 24 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 11, ∀ n : Fin (24 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 11, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 139 2 (family i) = ∑ j : Fin 11,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace139 : StrictTraceDelta 139 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 11 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
  let leftInverse : Fin 1 → Fin 11 → Fin 11 → ℤ :=
    ![![![2, 176, 68, 38, -98, -10, 78, -56, 30, 32, 46], ![-230, -68, -112, 58, 118, 2, -114, 44, -6, -72, -42], ![15, -74, 18, -43, 3, -75, 11, 72, -21, -6, -65], ![62, 208, -24, 30, -86, 182, 122, -96, 110, 8, 114], ![-195, -22, -70, -97, 125, -9, -143, 48, -55, -86, -139], ![-77, -134, 6, 13, 83, -107, 31, 24, -89, -2, -49], ![-45, 58, -54, -35, -9, 61, -33, -52, 63, 18, 31], ![206, -76, -48, -22, -90, -46, -2, -28, -26, 16, -18], ![128, -216, 88, 136, -40, 16, 72, 24, -48, 80, -8], ![10, 60, 12, -138, 2, -50, -102, 48, -14, -4, 66], ![126, 100, 184, 98, -106, 26, 158, -84, 86, 48, 110]]]
  exact fixedTrace_of_degeneracy_scaled (N := 139) (M := 139) (p := 2) (B := 48)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 656)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace139

end Paper60.SectionSeven.Brandt.Eight139
