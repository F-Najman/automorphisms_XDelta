import CheckEightInertBase

/-! # The common inert prime 5 at level 46

The lattice data at level 46 come from the Brandt module at 23.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight46

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 46 60 :=
  checkedGram
    !![2, 0, 1, 0; 0, 8, 0, -2; 1, 0, 12, 0; 0, -2, 0, 12]
    !![24, 0, -2, 0; 0, 6, 0, 1; -2, 0, 4, 0; 0, 1, 0, 4]
    !![1, 0, 1/2, 0; 0, 1, 0, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 8, 23/2, 23/2] ![7, 3, 3, 3]
    [1, 2, 0, 0, 4, 4, 6, 4, 10, 6, 12, 0, 26, 8, 16, 4, 24, 8, 22, 4, 24, 4, 24, 2, 44, 14, 22, 16, 28, 8, 52, 16, 52, 28, 28, 16, 58, 12, 40, 16, 60, 16, 64, 20, 68, 24, 0, 16, 74, 26, 48, 28, 62, 16, 74, 24, 84, 32, 58, 32, 112]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 46 60 :=
  checkedGram
    !![4, 0, -1, 0; 0, 4, 0, -2; -1, 0, 6, 0; 0, -2, 0, 24]
    !![12, 0, 2, 0; 0, 12, 0, 1; 2, 0, 8, 0; 0, 1, 0, 2]
    !![1, 0, -1/4, 0; 0, 1, 0, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 23/4, 23] ![5, 5, 4, 2]
    [1, 0, 4, 2, 6, 4, 6, 0, 8, 2, 8, 8, 12, 2, 20, 12, 20, 4, 30, 8, 36, 16, 12, 0, 46, 16, 34, 14, 44, 14, 32, 10, 42, 12, 40, 8, 62, 12, 32, 22, 60, 18, 44, 20, 48, 24, 4, 18, 106, 24, 52, 24, 68, 20, 74, 32, 80, 28, 46, 24, 116]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 46 60 :=
  checkedGram
    !![6, 2, 3, -1; 2, 6, 3, 1; 3, 3, 8, 0; -1, 1, 0, 12]
    !![10, -2, -3, 1; -2, 10, -3, -1; -3, -3, 8, 0; 1, -1, 0, 4]
    !![1, 1/3, 1/2, -1/6; 0, 1, 3/8, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 16/3, 23/4, 23/2] ![5, 5, 4, 3]
    [1, 0, 0, 4, 8, 0, 4, 0, 12, 4, 16, 8, 20, 4, 16, 8, 16, 8, 20, 8, 24, 16, 24, 0, 40, 16, 20, 12, 40, 12, 56, 4, 48, 8, 24, 16, 68, 16, 40, 28, 64, 20, 64, 16, 48, 24, 0, 20, 84, 16, 48, 32, 76, 16, 76, 32, 88, 24, 60, 16, 96]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 46 60 :=
  checkedGram
    !![4, 0, -1, 1; 0, 4, 1, 1; -1, 1, 12, 0; 1, 1, 0, 12]
    !![12, 0, 1, -1; 0, 12, -1, -1; 1, -1, 4, 0; -1, -1, 0, 4]
    !![1, 0, -1/4, 1/4; 0, 1, 1/4, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 23/2, 23/2] ![5, 5, 3, 3]
    [1, 0, 4, 0, 4, 0, 4, 8, 8, 8, 16, 0, 20, 8, 16, 8, 20, 8, 24, 8, 24, 8, 16, 0, 48, 0, 28, 16, 40, 8, 40, 16, 52, 24, 32, 32, 64, 16, 32, 16, 64, 8, 48, 8, 56, 40, 4, 16, 92, 16, 60, 24, 68, 24, 76, 16, 72, 32, 52, 16, 112]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 46 60 :=
  checkedGram
    !![4, 1, 0, 0; 1, 6, 0, 0; 0, 0, 8, 2; 0, 0, 2, 12]
    !![12, -2, 0, 0; -2, 8, 0, 0; 0, 0, 6, -1; 0, 0, -1, 4]
    !![1, 1/4, 0, 0; 0, 1, 0, 0; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![4, 23/4, 8, 23/2] ![5, 4, 3, 3]
    [1, 0, 2, 2, 4, 0, 8, 4, 12, 6, 12, 4, 18, 6, 12, 8, 22, 8, 22, 8, 28, 12, 24, 0, 42, 8, 24, 14, 40, 10, 44, 10, 44, 16, 32, 24, 62, 16, 36, 22, 64, 14, 60, 12, 56, 32, 2, 18, 88, 16, 62, 28, 66, 20, 72, 24, 84, 28, 56, 16, 116]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 46 60 :=
  checkedGram
    !![4, 0, -1, -1; 0, 8, 3, -3; -1, 3, 10, 2; -1, -3, 2, 10]
    !![12, 0, 1, 1; 0, 8, -3, 3; 1, -3, 6, -2; 1, 3, -2, 6]
    !![1, 0, -1/4, -1/4; 0, 1, 3/8, -3/8; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![4, 8, 69/8, 23/3] ![5, 4, 3, 3]
    [1, 0, 2, 0, 2, 4, 14, 4, 12, 4, 4, 4, 18, 4, 8, 12, 30, 4, 24, 8, 32, 12, 28, 0, 36, 8, 26, 16, 36, 12, 36, 16, 38, 20, 40, 16, 56, 12, 36, 16, 68, 12, 64, 16, 64, 32, 2, 16, 90, 24, 70, 20, 58, 24, 66, 24, 92, 32, 54, 24, 128]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 46 60 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 46 where
  U := !![-1849540, 0, 85247, 0; 0, -194594, 0, 1691135; -1958887, 0, -924770, 0; 0, 1958887, 0, 1897896]
  V := !![14, 0, -9, 0; 0, 18, 0, -9; 23, 0, -18, 0; 0, 23, 0, 14]
  Y := !![653636255352, 0, 499267686192, 0; 0, 520375484472, 0, 784644379184; 0, 0, 109991967396, 0; 0, 0, 0, 578969761084]
  E₁ := !![-520280, 0, 328509, 0; 0, 769422, 0, 552766; -1058568, 0, 745127, 0; 0, 1715469, 0, 194360]
  E₂ := !![-179643, 0, 206878, 0; 0, -459406, 0, 290421; -158249, 0, 404490, 0; 0, 498886, 0, 1423188]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 46 where
  U := !![1976567, -1766433, -1487662, 1302978; 0, 2183225, -1804800, 405886; 1679046, -1679046, 1034117, -1958887; 0, 2238728, 0, 1679047]
  V := !![13, -21, -4, -6; 0, 17, -22, -16; 0, 0, 5, 23; 0, 0, 0, 1]
  Y := !![524798626984, -1023868721096, 315243076560, -782652203272; 0, 1355725884824, -833705616624, 1721422590304; 0, 0, 437398296520, -515727495800; 0, 0, 0, 834346914860]
  E₁ := !![558595, -1555158, 511238, -358907; 0, 806844, -1240325, -1652959; 474513, -1387038, 769422, 839484; 0, 827356, -1070696, -742187]
  E₂ := !![412591, -1641903, 313581, 134269; -803022, 831178, -1161569, 502844; 182505, 936859, 112404, 626601; 0, 48668, 0, 36501]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 46 where
  U := !![389188, 0, -2196105, -2141431; 0, -1593799, -2147456, 301153; 279841, -1399205, -2238727, -1399205; 0, 0, 0, 559683]
  V := !![-9, 23, 13, 17; 0, -5, -6, 1; 23, 0, -22, 23; 0, 0, 0, 1]
  Y := !![15874868916, -113982889400, -232893316464, -163245904368; 0, 476248452212, 1479194848776, 531170046872; 0, 0, 1266456897832, 1132431260664; 0, 0, 0, 461604737692]
  E₁ := !![-1174198, 194594, 1160299, -1000775; -1073728, 173239, 1234931, -1101829; -1174115, 292008, 1332286, -1076779; 0, 0, 0, 12167]
  E₂ := !![2940, -1192327, -1276739, 380964; -36501, 355744, 525427, 161938; 60757, 669185, -27357, -121689; 0, 0, 0, 12167]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 46 where
  U := !![389188, 1958887, 0, 0; 0, 0, 1679047, -139920; -279841, 1313958, 0, 0; 0, 0, 0, 1]
  V := !![14, 0, 23, 0; 23, 0, -18, 0; 0, 1, 0, -12; 0, 0, 0, 1]
  Y := !![11139618520, -63574813728, 0, 0; 0, 364566245176, 0, 0; 0, 0, 245147724192, -40857856696; 0, 0, 0, 1702406640]
  E₁ := !![1097892, 0, -571927, 0; 0, 36501, 0, -441054; 571810, 0, -654078, 0; 0, 0, 0, 0]
  E₂ := !![-21472, 1253162, 0, 0; 304097, 465286, 0, 0; 0, 0, 36501, -3042; 0, 0, 0, 0]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 46 where
  U := !![-1849540, 0, -1771923, -1028627; 0, 1958888, -1224304, -91065; 839523, -279841, 1110524, 1862660; 0, -1958887, 0, -1343702]
  V := !![14, 0, -11, 1; 0, -22, 4, -3; 23, 23, 20, -2; 0, 23, 0, 6]
  Y := !![132540435812, -50035181456, 308710468256, 396984876000; 0, 1011233583604, -591654929280, 632592504160; 0, 0, 316678490552, 470142710936; 0, 0, 0, 664799088508]
  E₁ := !![-1448865, -1400275, -328120, -97336; -612152, -1594544, -361968, -86401; 810769, 1620429, 257747, 231173; 0, 265008, -170338, -47512]
  E₂ := !![-763659, 24334, -804841, -787690; 73002, -833440, 682104, 293156; -559760, 942943, -1015277, 308428; 0, 723937, -612152, -220798]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 46
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 46) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 60) :
    coeffLin 46 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, 0, -2, -2, -2; 2, 0, 0, 2, 2; 0, 0, 2, 2, 0; 0, 2, 4, 0, 2; -2, 0, -2, 0, -2]

private theorem sturm : (Gamma0 46).index ≤ 6 * 12 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (12 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 5 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 46 5 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace46 : StrictTraceDelta 46 5 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![2, 2, 2, 0, 1], ![-4, -2, -2, 2, 0], ![-2, 0, -4, 2, -1], ![6, 2, 6, -4, -1], ![-6, -2, -2, 0, 1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 46) (M := 46) (p := 5) (B := 60)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 8)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace46

end Paper60.SectionSeven.Brandt.Eight46
