import CheckEightInertBase

/-! # The common inert prime 2 at level 157

The lattice data at level 157 come from the Brandt module at 157.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight157

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 157) := ⟨by decide⟩

private def g0 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 40, 1; -1, -2, 1, 80]
    !![80, 1, 2, 1; 1, 40, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 157/4, 157/2] ![7, 5, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 4, 4, 0, 0, 0, 2, 4, 6, 4, 4, 4, 8, 8, 4, 6, 8, 12, 4, 4, 4, 0, 14, 12, 4, 8, 10, 4, 8, 0, 12, 16, 12, 12, 12, 0, 20, 8, 8, 2, 22, 12, 16, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 1; 0, 8, -1, 2; 1, -1, 20, 0; 1, 2, 0, 40]
    !![40, 0, -2, -1; 0, 20, 1, -1; -2, 1, 8, 0; -1, -1, 0, 4]
    !![1, 0, 1/4, 1/4; 0, 1, -1/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 157/8, 157/4] ![5, 3, 2, 1]
    [1, 0, 2, 0, 2, 0, 4, 0, 2, 0, 2, 2, 4, 4, 2, 2, 8, 0, 8, 2, 4, 4, 6, 6, 6, 8, 4, 4, 6, 4, 12, 6, 12, 10, 14, 8, 10, 8, 14, 14, 8, 8, 14, 10, 14, 10, 14, 8, 22, 12, 14, 4, 18, 6, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, 3, -1; -3, 14, -7, 3; 3, -7, 16, 3; -1, 3, 3, 22]
    !![22, 3, -3, 1; 3, 16, 7, -3; -3, 7, 14, -3; 1, -3, -3, 8]
    !![1, -3/8, 3/8, -1/8; 0, 1, -47/103, 21/103; 0, 0, 1, 3/8; 0, 0, 0, 1]
    ![8, 103/8, 1256/103, 157/8] ![3, 3, 3, 2]
    [1, 0, 0, 0, 2, 0, 0, 2, 6, 2, 0, 2, 4, 2, 4, 4, 10, 4, 4, 0, 2, 6, 6, 2, 12, 6, 8, 8, 6, 10, 10, 4, 16, 6, 8, 12, 12, 2, 2, 8, 8, 0, 16, 2, 14, 18, 10, 6, 22, 10, 20, 14, 16, 8, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 0, -1; -1, 10, -1, 0; 0, -1, 16, 2; -1, 0, 2, 20]
    !![20, 2, 0, 1; 2, 16, 1, 0; 0, 1, 10, -1; 1, 0, -1, 8]
    !![1, -1/8, 0, -1/8; 0, 1, -8/79, -1/79; 0, 0, 1, 1/8; 0, 0, 0, 1]
    ![8, 79/8, 1256/79, 157/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 2, 2, 0, 0, 4, 0, 4, 0, 6, 2, 2, 8, 4, 6, 0, 10, 6, 4, 4, 4, 14, 2, 10, 2, 8, 0, 16, 6, 10, 2, 8, 6, 14, 4, 14, 8, 8, 4, 14, 4, 14, 22, 12, 6, 18, 10, 14, 18, 16, 12, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![10, -1, -1, 1; -1, 12, 3, -1; -1, 3, 14, 1; 1, -1, 1, 16]
    !![16, 1, 1, -1; 1, 14, -3, 1; 1, -3, 12, -1; -1, 1, -1, 10]
    !![1, -1/10, -1/10, 1/10; 0, 1, 29/119, -9/119; 0, 0, 1, 1/10; 0, 0, 0, 1]
    ![10, 119/10, 1570/119, 157/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 2, 2, 2, 2, 0, 4, 2, 4, 4, 4, 6, 6, 2, 6, 2, 6, 6, 4, 2, 10, 4, 6, 2, 8, 4, 14, 8, 8, 6, 10, 8, 16, 4, 12, 12, 14, 4, 16, 4, 12, 14, 8, 10, 24, 10, 12, 8, 14, 8, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -1, -3; 0, 12, 3, -2; -1, 3, 14, 0; -3, -2, 0, 28]
    !![28, 0, 2, 3; 0, 14, -3, 1; 2, -3, 12, 0; 3, 1, 0, 6]
    !![1, 0, -1/6, -1/2; 0, 1, 1/4, -1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 157/12, 157/6] ![4, 3, 2, 2]
    [1, 0, 0, 2, 0, 0, 2, 2, 0, 6, 2, 2, 4, 0, 6, 0, 2, 2, 10, 0, 10, 6, 8, 2, 8, 6, 6, 12, 12, 8, 6, 2, 8, 12, 6, 6, 16, 8, 2, 4, 24, 10, 16, 8, 12, 4, 10, 6, 14, 6, 14, 12, 14, 6, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![12, 5, 3, -5; 5, 12, 5, -3; 3, 5, 18, 5; -5, -3, 5, 18]
    !![18, -5, -3, 5; -5, 18, -5, 3; -3, -5, 12, -5; 5, 3, -5, 12]
    !![1, 5/12, 1/4, -5/12; 0, 1, 45/119, -11/119; 0, 0, 1, 5/12; 0, 0, 0, 1]
    ![12, 119/12, 1884/119, 157/12] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 2, 0, 4, 4, 4, 4, 2, 6, 0, 0, 2, 12, 0, 12, 4, 4, 6, 4, 4, 2, 12, 14, 4, 8, 4, 4, 8, 6, 4, 16, 14, 8, 8, 24, 12, 16, 14, 12, 4, 6, 4, 20, 6, 12, 4, 14, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![10, 3, 5, -3; 3, 10, 3, -5; 5, 3, 20, 3; -3, -5, 3, 20]
    !![20, -3, -5, 3; -3, 20, -3, 5; -5, -3, 10, -3; 3, 5, -3, 10]
    !![1, 3/10, 1/2, -3/10; 0, 1, 15/91, -41/91; 0, 0, 1, 3/10; 0, 0, 0, 1]
    ![10, 91/10, 1570/91, 157/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 4, 0, 2, 0, 0, 8, 0, 4, 2, 6, 8, 0, 2, 4, 8, 12, 4, 4, 2, 12, 0, 6, 0, 14, 0, 16, 8, 0, 4, 6, 4, 20, 6, 16, 12, 20, 4, 12, 6, 12, 16, 10, 12, 20, 10, 4, 16, 10, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, 0; 0, 16, 1, 3; -1, 1, 30, 10; 0, 3, 10, 30]
    !![80, 0, 3, -1; 0, 10, 0, -1; 3, 0, 6, -2; -1, -1, -2, 6]
    !![1, 0, -1/2, 0; 0, 1, 1/16, 3/16; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![2, 16, 471/16, 157/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 0, 0, 4, 0, 0, 6, 6, 8, 0, 4, 6, 8, 8, 0, 20, 2, 14, 8, 8, 4, 12, 4, 14, 8, 4, 8, 18, 0, 4, 0, 12, 6, 20, 0, 12, 16, 12, 4, 8, 6, 20, 16, 12, 2, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g9 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, -1, -1; 2, 16, -4, -7; -1, -4, 22, 7; -1, -7, 7, 24]
    !![42, -5, 1, 0; -5, 12, 1, 3; 1, 1, 8, -2; 0, 3, -2, 8]
    !![1, 1/2, -1/4, -1/4; 0, 1, -7/30, -13/30; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![4, 15, 314/15, 157/8] ![5, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 0, 6, 0, 0, 2, 8, 4, 4, 4, 6, 2, 10, 2, 4, 8, 4, 4, 4, 8, 4, 10, 4, 8, 10, 4, 18, 6, 12, 8, 4, 4, 4, 8, 10, 4, 12, 8, 20, 12, 8, 6, 32, 14, 14, 12, 22, 4, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g10 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![8, -1, 4, -1; -1, 10, 4, -1; 4, 4, 12, -3; -1, -1, -3, 40]
    !![26, 7, -11, 0; 7, 20, -9, 0; -11, -9, 20, 1; 0, 0, 1, 4]
    !![1, -1/8, 1/2, -1/8; 0, 1, 36/79, -9/79; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![8, 79/8, 628/79, 157/4] ![4, 3, 3, 1]
    [1, 0, 0, 0, 2, 2, 6, 2, 2, 0, 2, 0, 0, 2, 4, 2, 10, 0, 2, 4, 6, 2, 8, 6, 10, 8, 6, 2, 8, 4, 14, 2, 4, 12, 10, 4, 22, 10, 16, 18, 10, 4, 14, 4, 10, 14, 16, 10, 14, 12, 16, 8, 14, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g11 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -1, 1; 0, 10, -1, -2; -1, -1, 12, 4; 1, -2, 4, 28]
    !![20, 0, 2, -1; 0, 16, 1, 1; 2, 1, 14, -2; -1, 1, -2, 6]
    !![1, 0, -1/8, 1/8; 0, 1, -1/10, -1/5; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![8, 10, 471/40, 157/6] ![3, 3, 3, 2]
    [1, 0, 0, 0, 2, 2, 2, 0, 0, 6, 2, 2, 2, 2, 2, 4, 4, 6, 2, 2, 8, 6, 8, 0, 18, 0, 10, 4, 14, 4, 12, 8, 6, 8, 4, 10, 20, 4, 8, 6, 14, 6, 20, 6, 6, 10, 10, 6, 10, 8, 16, 12, 10, 6, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g12 : CountedGram 157 54 :=
  checkedPrimeGram <| checkedGram
    !![12, -5, -2, -3; -5, 12, 3, 5; -2, 3, 14, 0; -3, 5, 0, 18]
    !![16, 6, 1, 1; 6, 18, -3, -4; 1, -3, 12, 1; 1, -4, 1, 10]
    !![1, -5/12, -1/6, -1/4; 0, 1, 26/119, 45/119; 0, 0, 1, -1/10; 0, 0, 0, 1]
    ![12, 119/12, 1570/119, 157/10] ![3, 3, 2, 2]
    [1, 0, 0, 0, 0, 0, 4, 4, 0, 2, 4, 2, 2, 2, 4, 4, 6, 4, 6, 2, 12, 2, 4, 6, 10, 4, 4, 6, 10, 2, 10, 2, 4, 8, 4, 6, 22, 12, 12, 12, 16, 6, 18, 6, 12, 12, 8, 8, 16, 6, 16, 4, 14, 8, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 13 → CountedGram 157 54 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12]

private noncomputable def family (i : Fin 12) : SH (Gamma0 157) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 12) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 12) (n : ℕ) (hn : n ≤ 54) :
    coeffLin 157 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 12) (Fin 12) ℤ :=
  !![-4, -2, -2, -4, -4, -4, -4, 0, 0, -4, -2, -4; 2, 4, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0; 2, 0, 2, 2, 0, 0, 0, 0, 0, 4, 2, 2; 0, 0, 2, 2, 2, 0, 0, 2, 0, 2, 4, 2; 0, 0, 0, 2, 2, 4, 0, 0, 0, 2, 2, 4; 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 2, 1; 0, 0, 0, 0, 0, 2, 4, 0, 0, 0, 0, 1; 0, 0, 0, 0, 0, 0, 0, 0, 2, -2, 0, 0; 0, 0, 0, 0, 0, 0, 0, 2, -4, 0, 0, 0; 0, 0, 0, 0, 0, 0, 0, -2, 0, -2, -2, 0; 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2, -2; 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, -2, -2]

private theorem sturm : (Gamma0 157).index ≤ 6 * 27 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 12, ∀ n : Fin (27 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 12, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 157 2 (family i) = ∑ j : Fin 12,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace157 : StrictTraceDelta 157 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 12 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]
  let leftInverse : Fin 1 → Fin 12 → Fin 12 → ℤ :=
    ![![![-16, -16, 48, -100, -128, -44, -148, 40, -24, 64, 4, -128], ![-16, -16, 48, -126, -128, -44, -148, 92, 2, 90, 4, -154], ![0, 0, -52, 208, 156, 52, 208, -104, 0, -104, 0, 208], ![32, -72, 8, 44, 48, -16, 36, -80, -56, -76, 44, 48], ![-40, -40, 68, -120, -112, -32, -136, 48, -8, 56, -16, -112], ![-2, -28, 32, -175, -146, -12, -194, 122, 23, 125, -6, -159], ![-6, 20, 44, -161, -126, -36, -166, 106, 17, 115, -18, -165], ![32, -20, 8, -60, -56, -16, -68, 24, -4, 28, -8, -56], ![-4, 48, -40, 40, 72, 28, 80, -16, 20, -36, -12, 72], ![-8, -8, 24, -102, -64, 4, -100, 72, 14, 58, -24, -90], ![-12, 40, -68, 172, 164, 32, 188, -100, 8, -108, 16, 164], ![20, 72, -112, 320, 264, 68, 380, -180, 4, -184, 8, 316]]]
  exact fixedTrace_of_degeneracy_scaled (N := 157) (M := 157) (p := 2) (B := 54)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 104)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace157

end Paper60.SectionSeven.Brandt.Eight157
