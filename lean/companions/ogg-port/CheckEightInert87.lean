import CheckEightInertBase

/-! # The common inert prime 5 at level 87

The lattice data at level 87 come from the Brandt module at 3.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight87

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 87 100 :=
  checkedGram
    !![2, -1, -1, 0; -1, 4, -1, 1; -1, -1, 26, 12; 0, 1, 12, 50]
    !![52, 14, 3, -1; 14, 26, 2, -1; 3, 2, 4, -1; -1, -1, -1, 2]
    !![1, -1/2, -1/2, 0; 0, 1, -3/7, 2/7; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 7/2, 174/7, 87/2] ![10, 7, 3, 2]
    [1, 2, 4, 0, 6, 0, 0, 2, 8, 2, 0, 4, 0, 6, 8, 4, 12, 12, 4, 8, 4, 0, 12, 12, 2, 22, 16, 0, 26, 24, 12, 8, 24, 10, 32, 16, 6, 16, 28, 8, 20, 16, 4, 20, 28, 0, 32, 12, 8, 24, 60, 6, 34, 36, 0, 28, 60, 4, 72, 16, 28, 28, 28, 2, 50, 40, 24, 30, 68, 12, 48, 16, 8, 36, 44, 0, 64, 28, 24, 20, 60, 2, 48, 28, 16, 20, 56, 22, 62, 44, 0, 34, 64, 8, 44, 40, 22, 32, 68, 4, 122]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 87 100 :=
  checkedGram
    !![4, 2, -2, 1; 2, 8, 1, -2; -2, 1, 14, 5; 1, -2, 5, 26]
    !![30, -9, 6, -3; -9, 14, -3, 2; 6, -3, 8, -2; -3, 2, -2, 4]
    !![1, 1/2, -1/2, 1/4; 0, 1, 2/7, -5/14; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 7, 87/7, 87/4] ![8, 5, 4, 3]
    [1, 0, 2, 0, 4, 0, 0, 4, 8, 0, 4, 4, 2, 4, 14, 4, 16, 8, 2, 12, 12, 4, 12, 8, 4, 16, 14, 0, 24, 24, 12, 12, 26, 4, 28, 16, 4, 12, 24, 8, 28, 16, 8, 16, 30, 0, 24, 20, 10, 20, 46, 4, 32, 24, 0, 36, 48, 8, 72, 24, 24, 28, 40, 4, 48, 40, 14, 28, 58, 12, 52, 24, 8, 28, 48, 8, 60, 40, 16, 36, 68, 0, 56, 40, 22, 36, 44, 24, 68, 40, 4, 44, 60, 16, 52, 48, 28, 36, 64, 4, 108]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 87 100 :=
  checkedGram
    !![8, 0, -3, 4; 0, 8, -4, 3; -3, -4, 14, -3; 4, 3, -3, 14]
    !![14, 3, 3, -4; 3, 14, 4, -3; 3, 4, 8, 0; -4, -3, 0, 8]
    !![1, 0, -3/8, 1/2; 0, 1, -1/2, 3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 87/8, 87/8] ![5, 5, 4, 4]
    [1, 0, 0, 0, 4, 0, 0, 8, 12, 0, 0, 4, 0, 0, 16, 8, 20, 12, 0, 8, 8, 4, 12, 0, 4, 16, 8, 0, 28, 24, 16, 16, 28, 0, 28, 16, 4, 16, 32, 4, 32, 24, 12, 8, 28, 0, 16, 20, 12, 16, 48, 0, 36, 24, 0, 48, 44, 8, 72, 24, 24, 24, 40, 8, 40, 32, 8, 24, 60, 8, 48, 24, 12, 24, 40, 16, 64, 44, 20, 32, 72, 0, 56, 48, 20, 48, 40, 24, 64, 36, 0, 56, 64, 24, 60, 32, 24, 56, 56, 4, 108]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 87 100 :=
  checkedGram
    !![8, 4, 0, 1; 4, 10, 3, 2; 0, 3, 12, 6; 1, 2, 6, 14]
    !![14, -6, 2, -1; -6, 12, -3, 0; 2, -3, 10, -4; -1, 0, -4, 8]
    !![1, 1/2, 0, 1/8; 0, 1, 3/8, 3/16; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![8, 8, 87/8, 87/8] ![5, 5, 4, 4]
    [1, 0, 0, 0, 2, 4, 2, 4, 4, 0, 12, 4, 4, 8, 8, 0, 10, 4, 0, 8, 24, 4, 14, 12, 8, 8, 16, 0, 22, 24, 4, 16, 28, 4, 14, 20, 2, 16, 24, 4, 40, 16, 14, 16, 36, 4, 28, 20, 16, 24, 32, 8, 42, 12, 2, 24, 44, 12, 70, 24, 12, 24, 44, 4, 52, 36, 12, 28, 44, 8, 60, 36, 4, 24, 44, 16, 48, 44, 14, 40, 76, 0, 44, 32, 24, 48, 60, 24, 80, 28, 12, 52, 68, 12, 70, 56, 26, 40, 64, 4, 70]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 87 100 :=
  checkedGram
    !![10, 2, 0, -3; 2, 10, 3, 0; 0, 3, 10, 2; -3, 0, 2, 10]
    !![10, -2, 0, 3; -2, 10, -3, 0; 0, -3, 10, -2; 3, 0, -2, 10]
    !![1, 1/5, 0, -3/10; 0, 1, 5/16, 1/16; 0, 0, 1, 1/5; 0, 0, 0, 1]
    ![10, 48/5, 145/16, 87/10] ![4, 4, 4, 4]
    [1, 0, 0, 0, 0, 8, 0, 4, 4, 0, 16, 0, 4, 4, 12, 0, 12, 0, 0, 8, 24, 8, 8, 8, 12, 16, 20, 0, 20, 24, 0, 24, 24, 4, 8, 16, 0, 16, 24, 0, 40, 8, 16, 24, 36, 8, 32, 32, 20, 12, 32, 12, 44, 16, 0, 16, 40, 8, 72, 32, 8, 24, 56, 4, 56, 32, 12, 12, 36, 0, 56, 32, 4, 24, 48, 16, 56, 56, 8, 48, 72, 0, 40, 40, 28, 48, 56, 24, 92, 32, 16, 52, 72, 16, 72, 48, 28, 48, 60, 0, 64]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 87 100 :=
  checkedGram
    !![6, 3, 3, -3; 3, 10, 3, -5; 3, 3, 12, 3; -3, -5, 3, 20]
    !![20, -3, -5, 3; -3, 12, -3, 3; -5, -3, 10, -3; 3, 3, -3, 6]
    !![1, 1/2, 1/2, -1/2; 0, 1, 3/17, -7/17; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![6, 17/2, 174/17, 29/2] ![6, 5, 4, 3]
    [1, 0, 0, 2, 0, 4, 4, 0, 2, 0, 12, 10, 6, 8, 4, 0, 8, 6, 0, 4, 28, 2, 24, 12, 8, 0, 24, 2, 16, 22, 0, 8, 22, 4, 16, 28, 0, 16, 16, 6, 56, 20, 8, 20, 42, 4, 36, 18, 12, 32, 8, 12, 48, 16, 4, 24, 46, 8, 68, 28, 4, 20, 32, 0, 56, 20, 12, 32, 34, 12, 76, 40, 2, 36, 48, 22, 48, 30, 16, 24, 96, 0, 56, 24, 26, 64, 56, 24, 72, 34, 12, 40, 76, 8, 56, 56, 24, 36, 88, 10, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 87 100 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 87 where
  U := !![26795638, -15923185, -25172869, -15354807; 22420333, 23966514, -11214103, -12512973; 0, 0, 9129744, -2383280; 0, 0, 12142301, 15247962]
  V := !![-36, 34, -33, 38; -28, 22, -24, 21; 0, 0, -12, -25; 0, 0, -2, 15]
  Y := !![12903238535418, 11618507742957, -19160499984174, -9268402067874; 0, 20505271763169, 4240568354130, -1807007959845; 0, 0, 79295081525073, 123065897758128; 0, 0, 0, 63791238163851]
  E₁ := !![-5963147, 6445306, -1946156, 12446517; -16990740, 14822467, -13281289, 16642844; 0, 0, -1204487, -3034400; 0, 0, -2025328, -860208]
  E₂ := !![-2325881, 15955128, 7874364, 9027618; -2954374, 11185201, 5678213, 6115576; 0, 0, -4748442, -4052870; 0, 0, 1883621, 2683747]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 87 where
  U := !![-2, 16349900, -8327684, 27904491; 0, -24589961, -25035005, 9341842; 0, 0, -20265245, -10822619; 0, 0, 0, -6011888]
  V := !![43, 22, -29, -41; 0, 13, -28, -30; 0, 0, -20, -10; 0, 0, 0, 31]
  Y := !![0, -1317006, -658503, -1317006; 0, 21594195371574, 25605530270865, 6732119156607; 0, 0, 66403547221977, 81434051383266; 0, 0, 0, 48810144116664]
  E₁ := !![-1, 2443088, -3347626, 5262289; 0, -3674362, 13669184, 14685586; 0, 0, 4658677, -1526997; 0, 0, 0, -2142167]
  E₂ := !![-1, 1862834, -3691591, 22594908; 0, -3674362, 2781285, 6952114; 0, 0, 4658677, 3178980; 0, 0, 0, -2142167]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 87 where
  U := !![-2, 16349899, 20300918, -14665349; 0, -24589961, 3577320, -9033959; 0, 0, -20265245, 8348142; 0, 0, 0, -6011888]
  V := !![43, -28, -38, 39; 0, 13, 33, 23; 0, 0, -20, 18; 0, 0, 0, 31]
  Y := !![0, -1317006, -1317006, 658503; 0, 21594194713071, 6732119156607, 4744024188768; 0, 0, 71124588339039, -47432000064132; 0, 0, 0, 19600798137579]
  E₁ := !![-1, 2443089, 1534809, 3296992; 0, -3674362, -10149599, -8979656; 0, 0, 4658677, -1218184; 0, 0, 0, -2142167]
  E₂ := !![-1, 15994995, 17733952, -10682209; 0, -3674362, -7152275, 227285; 0, 0, 4658677, -3162952; 0, 0, 0, -2142167]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 87 where
  U := !![15519361, -38970, -18172533, -3465375; 17682025, -9539177, -16336538, -9532046; 0, 12731058, -19301247, -10437167; 0, -13438339, 0, 7817522]
  V := !![37, 12, 36, -42; 0, 36, 32, 5; 29, -29, 33, 10; 0, 0, -29, 18]
  Y := !![6801664975443, -13649106445434, -5790994571043, -1008967515642; 0, 57477042545715, -27029394186687, -61845130664298; 0, 0, 54529394127354, 36865485764334; 0, 0, 0, 22016081122596]
  E₁ := !![542677, 8181987, 669566, -10300116; 2074429, 3937167, 788768, -12934289; -6433749, 11701773, 840581, -3646278; 0, -5560692, -7548678, 845100]
  E₂ := !![9039088, 10423176, -17968587, -10881349; 7316700, -36876, -13859256, -7333970; -720888, 6451121, -7933161, -1038136; 0, -7024032, 6433749, 5096474]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 87 where
  U := !![9563676, 6406051, -4606021, -14182763; -8138291, -17512637, 20272983, 7651742; -21925711, 0, 7689877, 28340118; -16267463, 0, 5695272, -1245861]
  V := !![-12, -21, -39, 13; 20, 5, 35, 12; 0, 0, -38, 40; 29, -29, 8, -2]
  Y := !![202423527849159, 10961016203565, -149870823417684, -245446217506908; 0, 8811600512283, -19586329509663, -7799246974215; 0, 0, 34905323176749, 90020747439432; 0, 0, 0, 122512053273930]
  E₁ := !![-4574060, 2787278, -1002355, 520978; -352790, -1592639, -11548372, 5513407; 12470942, -4154293, 9075958, -392177; 1828501, 4341916, 4690159, 216386]
  E₂ := !![8043284, 3343595, -6854334, -12781083; -9333648, 466182, 3985442, 8408704; 2097454, 0, -740281, -12951252; 4258463, 7972896, -7716812, -4643540]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 87
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 87) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 100) :
    coeffLin 87 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![2, 0, 2, 0, 2; 0, 2, 0, 0, 2; 0, -2, 0, -2, -2; -2, -2, -2, 0, -2; 0, 2, -2, -2, -2]

private theorem sturm : (Gamma0 87).index ≤ 6 * 20 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (20 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 5 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 87 5 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace87 : StrictTraceDelta 87 5 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 6]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![-4, 2, 0, 0, 0], ![1, -2, 2, 1, -1], ![0, 0, -4, 0, 2], ![1, 0, 0, -1, -1], ![0, 0, 2, 0, 0]]]
  exact fixedTrace_of_degeneracy_scaled (N := 87) (M := 87) (p := 5) (B := 100)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace87

end Paper60.SectionSeven.Brandt.Eight87
