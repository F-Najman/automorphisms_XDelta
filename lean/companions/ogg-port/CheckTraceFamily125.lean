import CheckEightInertBase

/-! # Trace certificate at prime 2 for level 125

The lattice data at level 125 come from one genus of quaternary forms.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight125

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 125 50 :=
  checkedGram
    !![14, -7, -7, 6; -7, 14, 6, -7; -7, 6, 16, 2; 6, -7, 2, 16]
    !![16, 2, 7, -6; 2, 16, -6, 7; 7, -6, 14, -7; -6, 7, -7, 14]
    !![1, -1/2, -1/2, 3/7; 0, 1, 5/21, -8/21; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![14, 21/2, 250/21, 125/14] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 0, 6, 12, 6, 0, 0, 0, 0, 6, 0, 12, 0, 6, 0, 0, 18, 12, 6, 24, 6, 12, 18, 6, 0, 0, 0, 12, 0, 12, 0, 18, 24, 12, 12, 0, 12, 30, 24, 24, 0, 18, 0, 36, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 125 50 :=
  checkedGram
    !![12, -6, 2, -5; -6, 12, -5, 3; 2, -5, 16, -8; -5, 3, -8, 16]
    !![16, 8, 3, 5; 8, 16, 5, 2; 3, 5, 12, 6; 5, 2, 6, 12]
    !![1, -1/2, 1/6, -5/12; 0, 1, -4/9, 1/18; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![12, 9, 125/9, 125/12] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 6, 0, 6, 6, 0, 6, 6, 0, 0, 0, 6, 6, 12, 12, 0, 0, 12, 6, 12, 6, 6, 12, 12, 6, 0, 6, 18, 12, 24, 0, 24, 12, 18, 6, 0, 6, 24, 6, 18, 0, 12, 6, 30, 18, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 125 50 :=
  checkedGram
    !![12, -6, -3, 2; -6, 12, 5, -5; -3, 5, 16, -9; 2, -5, -9, 16]
    !![14, 7, 1, 1; 7, 16, -2, 3; 1, -2, 12, 6; 1, 3, 6, 12]
    !![1, -1/2, -1/4, 1/6; 0, 1, 7/18, -4/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![12, 9, 125/9, 125/12] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 0, 6, 2, 4, 4, 0, 4, 8, 4, 4, 0, 4, 4, 10, 8, 0, 2, 8, 6, 14, 6, 12, 10, 14, 10, 0, 8, 16, 12, 20, 0, 24, 8, 12, 8, 0, 6, 26, 8, 16, 0, 12, 12, 32, 18, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 125 50 :=
  checkedGram
    !![8, -2, -2, -1; -2, 12, -5, -4; -2, -5, 14, 5; -1, -4, 5, 18]
    !![18, 5, 4, 1; 5, 14, 5, 2; 4, 5, 12, -2; 1, 2, -2, 8]
    !![1, -1/4, -1/4, -1/8; 0, 1, -11/23, -17/46; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![8, 23/2, 250/23, 125/8] ![3, 3, 3, 2]
    [1, 0, 0, 0, 2, 0, 2, 2, 6, 4, 0, 4, 6, 2, 4, 0, 10, 4, 10, 6, 0, 8, 10, 6, 14, 6, 6, 12, 12, 4, 0, 6, 16, 10, 14, 0, 22, 12, 14, 14, 0, 12, 26, 10, 22, 0, 18, 8, 32, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 125 50 :=
  checkedGram
    !![6, 0, -3, -1; 0, 12, 5, -6; -3, 5, 14, -2; -1, -6, -2, 24]
    !![24, -2, 6, 1; -2, 14, -5, 3; 6, -5, 12, 0; 1, 3, 0, 6]
    !![1, 0, -1/2, -1/6; 0, 1, 5/12, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 12, 125/12, 125/6] ![4, 3, 3, 2]
    [1, 0, 0, 2, 0, 0, 2, 4, 4, 4, 0, 0, 6, 4, 8, 0, 8, 4, 8, 0, 0, 14, 8, 4, 22, 6, 16, 10, 12, 6, 0, 4, 12, 8, 12, 0, 20, 12, 12, 12, 0, 10, 22, 14, 20, 0, 16, 10, 34, 14, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 125 50 :=
  checkedGram
    !![6, -1, -2, 2; -1, 8, -2, 3; -2, -2, 12, 1; 2, 3, 1, 34]
    !![24, 5, 5, -2; 5, 18, 4, -2; 5, 4, 12, -1; -2, -2, -1, 4]
    !![1, -1/6, -1/3, 1/3; 0, 1, -14/47, 20/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 500/47, 125/4] ![4, 3, 3, 1]
    [1, 0, 0, 2, 2, 0, 4, 2, 6, 0, 0, 2, 4, 0, 10, 0, 4, 6, 10, 2, 0, 6, 12, 4, 14, 6, 16, 12, 10, 14, 0, 12, 14, 8, 10, 0, 24, 16, 18, 16, 0, 10, 20, 12, 16, 0, 16, 4, 32, 14, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedLevelGram 125 50 :=
  checkedGram
    !![6, -2, -1, -1; -2, 6, 0, 3; -1, 0, 8, 0; -1, 3, 0, 64]
    !![24, 8, 3, 0; 8, 24, 1, -1; 3, 1, 16, 0; 0, -1, 0, 2]
    !![1, -1/3, -1/6, -1/6; 0, 1, -1/16, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 16/3, 125/16, 125/2] ![4, 4, 3, 1]
    [1, 0, 0, 4, 4, 0, 2, 6, 4, 2, 0, 6, 4, 4, 4, 0, 10, 4, 6, 8, 0, 4, 8, 2, 8, 6, 2, 10, 10, 6, 0, 10, 8, 4, 12, 0, 24, 16, 12, 18, 0, 14, 18, 20, 22, 0, 20, 8, 36, 10, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g7 : CountedLevelGram 125 50 :=
  checkedGram
    !![4, 1, -2, -2; 1, 12, 3, 4; -2, 3, 18, 5; -2, 4, 5, 24]
    !![36, -5, 4, 3; -5, 12, -2, -2; 4, -2, 8, -1; 3, -2, -1, 6]
    !![1, 1/4, -1/2, -1/2; 0, 1, 14/47, 18/47; 0, 0, 1, 1/6; 0, 0, 0, 1]
    ![4, 47/4, 750/47, 125/6] ![5, 3, 2, 2]
    [1, 0, 2, 0, 0, 0, 2, 2, 2, 6, 0, 2, 8, 6, 4, 0, 10, 2, 8, 4, 0, 12, 6, 8, 20, 6, 10, 8, 16, 2, 0, 2, 16, 14, 16, 0, 20, 4, 12, 10, 0, 10, 26, 12, 22, 0, 16, 18, 26, 14, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g8 : CountedLevelGram 125 50 :=
  checkedGram
    !![2, 0, 0, 1; 0, 16, 3, 1; 0, 3, 24, 8; 1, 1, 8, 24]
    !![64, 0, 1, -3; 0, 8, -1, 0; 1, -1, 6, -2; -3, 0, -2, 6]
    !![1, 0, 0, 1/2; 0, 1, 3/16, 1/16; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![2, 16, 375/16, 125/6] ![7, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 2, 6, 0, 0, 10, 4, 4, 0, 10, 6, 12, 4, 0, 16, 8, 6, 16, 6, 8, 8, 16, 0, 0, 4, 18, 16, 8, 0, 14, 4, 14, 12, 0, 8, 24, 2, 28, 0, 24, 14, 30, 14, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 9 → CountedLevelGram 125 50 := ![g0, g1, g2, g3, g4, g5, g6, g7, g8]

private def iso0 : IsoCert g0.G g1.G 125 where
  U := !![-369, 738, 7136, -7252; -738, 369, -7505, -754; 0, 0, 7382, -4243; 0, 0, 861, 7257]
  V := !![-7, 14, 11, -5; -14, 7, 9, -9; 0, 0, 6, -6; 0, 0, 12, 6]
  Y := !![22875, -22875, 376625, 280750; 0, 22875, 280750, -242250; 0, 0, 7689250, 907625; 0, 0, 0, 2911500]
  E₁ := !![-62, 0, -333, -729; 0, -62, -471, 327; 0, 0, -53, -558; 0, 0, 738, 307]
  E₂ := !![-62, 0, -625, -342; 0, -62, -750, -58; 0, 0, 313, -552; 0, 0, 750, -59]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 125 where
  U := !![-369, 738, 7751, -7744; -738, 369, 615, 6628; 0, 0, 7382, -4243; 0, 0, 861, 7257]
  V := !![-7, 14, 7, -7; -14, 7, 10, -1; 0, 0, 6, -6; 0, 0, 12, 6]
  Y := !![22875, -22875, -126750, -176875; 0, 22875, 318875, -272750; 0, 0, 4059750, -2210375; 0, 0, 0, 4141750]
  E₁ := !![-62, 0, -333, -729; 0, -62, 654, 327; 0, 0, -53, -558; 0, 0, 738, 307]
  E₂ := !![-62, 0, 0, 532; 0, -62, -250, 841; 0, 0, 313, -552; 0, 0, 750, -59]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 125 where
  U := !![-7782, -3171, -4438, 3624; 61, 3891, 6494, -2040; 0, 0, -2603, 3859; 0, 0, 5206, 739]
  V := !![-11, -16, 40, 1; -44, 22, 6, -62; 0, 0, 16, -46; 0, 0, 61, -32]
  Y := !![3418125, 4496875, 3653250, -2659500; 0, 2101875, 3651250, -2195500; 0, 0, 2569375, -1593375; 0, 0, 0, 1468125]
  E₁ := !![1801, 438, -1442, 2216; -1375, 677, 42, -3797; 0, 0, 1550, -30; 0, 0, 1027, -2105]
  E₂ := !![677, -219, -1232, 1183; 2750, 1801, -2, -1816; 0, 0, -2249, 222; 0, 0, -2603, 1694]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 125 where
  U := !![3952, -369, -4782, 6082; 0, -738, 2815, 6175; 0, 0, 7198, -5806; 0, 0, 0, -4013]
  V := !![13, 56, 62, -37; 0, -52, 60, -45; 0, 0, 12, 6; 0, 0, 0, 48]
  Y := !![874625, 0, -4332625, 1849125; 0, 22875, -280750, -391875; 0, 0, 8694250, -7530875; 0, 0, 0, 6137250]
  E₁ := !![411, 1924, 1324, 1069; 0, 307, -84, 2772; 0, 0, 691, -1884; 0, 0, 0, -1541]
  E₂ := !![411, -369, 4334, 1707; 0, 307, 2284, -3911; 0, 0, 691, -750; 0, 0, 0, -1541]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 125 where
  U := !![3952, 1914, -1843, 5807; 0, -63, -2999, 7698; 0, 0, 7156, -2784; 0, 0, 0, -6479]
  V := !![13, 14, -30, 52; 0, -2, -8, -6; 0, 0, -4, 59; 0, 0, 0, 6]
  Y := !![874625, 861125, -1735750, 253750; 0, 212125, -847625, 74625; 0, 0, 3370125, -5390875; 0, 0, 0, 7038500]
  E₁ := !![411, 412, -1012, 961; 0, 1, 100, -1043; 0, 0, -229, 3244; 0, 0, 0, -311]
  E₂ := !![411, 192, -2245, -561; 0, 1, -410, 366; 0, 0, -229, -2969; 0, 0, 0, -311]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso5 : IsoCert g0.G g6.G 125 where
  U := !![3952, 4137, 6419, -5805; 0, 492, -1036, -1669; 0, 0, -2901, 1793; 0, 0, 5802, 0]
  V := !![13, -43, -39, -17; 0, -47, -51, -34; 0, 0, 0, -12; 0, 0, 32, 16]
  Y := !![874625, 1722250, 4813125, -2596875; 0, 858000, 4576125, -2608125; 0, 0, 8475000, -6734625; 0, 0, 0, 2145500]
  E₁ := !![411, -2915, -4407, -3022; 0, -185, -628, -248; 0, 0, 459, 508; 0, 0, 0, -557]
  E₂ := !![411, 261, 1140, -589; 0, -185, -5, -104; 0, 0, -557, 0; 0, 0, 0, 459]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso6 : IsoCert g0.G g7.G 125 where
  U := !![-369, -6813, 7427, -2105; 0, -5629, -1138, 3740; 0, 0, -2, -598; 0, 0, 0, -4013]
  V := !![21, 13, 24, -24; 0, 31, -14, 24; 0, 0, 62, 23; 0, 0, 0, 48]
  Y := !![7625, 165250, -330500, 223000; 0, 2226125, -3043000, -7500; 0, 0, 3635750, -5322625; 0, 0, 0, 3632375]
  E₁ := !![-62, -1728, 4376, -679; 0, -1396, 66, 146; 0, 0, -1, -230; 0, 0, 0, -1541]
  E₂ := !![-62, -1730, 1129, 691; 0, -1396, -282, 224; 0, 0, -1, -1035; 0, 0, 0, -1541]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso7 : IsoCert g0.G g8.G 125 where
  U := !![3891, -738, 6340, 2740; 7782, 0, -2340, 167; 0, 0, 3578, -6405; 0, 0, 0, -4013]
  V := !![0, 43, 40, 37; -52, 26, -35, -26; 0, 0, -8, -20; 0, 0, 0, 48]
  Y := !![2543500, 0, -972750, 111625; 0, 30500, -472875, -342125; 0, 0, 2535500, -235500; 0, 0, 0, 4905000]
  E₁ := !![307, 1185, 1046, 1343; 0, 2677, 2640, 2742; 0, 0, -229, -3032; 0, 0, 0, -1541]
  E₂ := !![2677, 0, 340, -3180; 0, 307, -4126, 1523; 0, 0, -229, 1052; 0, 0, 0, -1541]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 8) → IsoCert (grams 0).G (grams i.succ).G 125
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨5, _⟩ => iso5
  | ⟨6, _⟩ => iso6
  | ⟨7, _⟩ => iso7
  | ⟨k + 8, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 8) : SH (Gamma0 125) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 8) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 8) (n : ℕ) (hn : n ≤ 50) :
    coeffLin 125 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 8) (Fin 8) ℤ :=
  !![12, 8, 7, 2, 4, 7, 4, 7; -9, -3, -3, 6, 3, 0, 3, 0; -9, -12, -12, -12, -15, -21, -15, -21; 9, 9, 0, 3, 0, -6, 0, -6; 0, 0, 3, 0, 0, 9, 3, 6; 0, 0, 0, 0, 3, 0, 0, 0; 0, 0, 3, 0, 3, 6, 0, 9; 0, 0, 0, 0, 0, 0, 3, 0]

private theorem sturm : (Gamma0 125).index ≤ 6 * 25 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 8, ∀ n : Fin (25 + 1),
    ((3 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 8, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 125 2 (family i) = ∑ j : Fin 8,
      ((A j i : ℂ) / ((3 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace125 : StrictTraceDelta 125 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 6, 7, 8, 9]
  let leftInverse : Fin 1 → Fin 8 → Fin 8 → ℤ :=
    ![![![-4, 1, 10, 1, 2, -6, 3, 6], ![12, -3, -12, 0, 6, 9, -3, -3], ![-30, -15, -9, 6, -6, -3, -3, 0], ![-15, -15, 6, -9, -6, -3, -3, 0], ![9, 9, 3, -3, 0, -3, 3, -6], ![3, 3, 3, 6, 3, 3, 0, 3], ![0, 15, 0, 0, 0, 0, 0, 0], ![15, 0, 0, 0, 0, 0, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 125) (M := 125) (p := 2) (B := 50)
    (by decide) (by decide) family q coeff_family A (d := 3) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 30)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace125

end Paper60.SectionSeven.Brandt.Eight125
