import CheckEightInertBase

/-! # The common inert prime 3 at level 58

The lattice data at level 58 come from the Brandt module at 29.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight58

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 58 45 :=
  checkedGram
    !![2, -1, 1, 0; -1, 8, -1, 2; 1, -1, 16, -4; 0, 2, -4, 16]
    !![32, 4, -2, -1; 4, 8, 0, -1; -2, 0, 4, 1; -1, -1, 1, 4]
    !![1, -1/2, 1/2, 0; 0, 1, -1/15, 4/15; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![2, 15/2, 232/15, 29/2] ![7, 3, 2, 2]
    [1, 2, 0, 0, 6, 0, 4, 0, 6, 6, 12, 2, 18, 4, 14, 10, 22, 6, 12, 6, 20, 10, 16, 8, 28, 6, 22, 10, 20, 0, 32, 12, 36, 16, 32, 16, 58, 8, 24, 8, 54, 14, 52, 14, 40, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 58 45 :=
  checkedGram
    !![4, -1, 0, -2; -1, 4, -1, 0; 0, -1, 8, 4; -2, 0, 4, 32]
    !![16, 4, 0, 1; 4, 16, 2, 0; 0, 2, 8, -1; 1, 0, -1, 2]
    !![1, -1/4, 0, -1/2; 0, 1, -4/15, -2/15; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 15/4, 116/15, 29] ![4, 4, 3, 1]
    [1, 0, 4, 2, 2, 4, 6, 2, 12, 0, 6, 2, 10, 2, 8, 2, 12, 12, 22, 8, 26, 8, 16, 10, 40, 6, 18, 18, 38, 0, 36, 6, 40, 14, 26, 10, 36, 20, 34, 22, 46, 12, 42, 2, 46, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 58 45 :=
  checkedGram
    !![6, 3, -2, -1; 3, 8, 2, 2; -2, 2, 8, 0; -1, 2, 0, 16]
    !![16, -8, 6, 2; -8, 12, -5, -2; 6, -5, 10, 1; 2, -2, 1, 4]
    !![1, 1/2, -1/3, -1/6; 0, 1, 6/13, 5/13; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![6, 13/2, 232/39, 29/2] ![4, 4, 3, 2]
    [1, 0, 0, 2, 8, 2, 2, 0, 4, 6, 10, 2, 22, 2, 16, 6, 20, 8, 14, 4, 18, 8, 18, 12, 22, 10, 26, 10, 24, 0, 38, 14, 32, 14, 24, 16, 54, 12, 20, 14, 54, 4, 56, 10, 46, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 58 45 :=
  checkedGram
    !![4, 1, -2, 0; 1, 10, 4, -1; -2, 4, 12, 4; 0, -1, 4, 12]
    !![18, -4, 5, -2; -4, 8, -4, 2; 5, -4, 8, -3; -2, 2, -3, 6]
    !![1, 1/4, -1/2, 0; 0, 1, 6/13, -4/39; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 39/4, 116/13, 29/3] ![5, 3, 3, 3]
    [1, 0, 2, 0, 0, 2, 10, 4, 14, 2, 8, 4, 8, 6, 4, 8, 16, 4, 26, 4, 26, 12, 14, 4, 42, 10, 12, 12, 36, 0, 30, 4, 34, 14, 32, 12, 42, 12, 32, 20, 44, 16, 36, 12, 44, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 58 45 :=
  checkedGram
    !![4, 0, 2, 0; 0, 8, 1, -3; 2, 1, 12, -4; 0, -3, -4, 12]
    !![16, 0, -3, -1; 0, 8, 0, 2; -3, 0, 6, 2; -1, 2, 2, 6]
    !![1, 0, 1/2, 0; 0, 1, 1/8, -3/8; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![4, 8, 87/8, 29/3] ![4, 3, 3, 3]
    [1, 0, 2, 0, 2, 0, 10, 2, 10, 8, 8, 4, 8, 6, 12, 12, 12, 0, 18, 0, 22, 12, 20, 6, 44, 14, 16, 4, 38, 0, 28, 12, 38, 14, 22, 18, 44, 4, 42, 12, 48, 8, 34, 20, 48, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 58 45 :=
  checkedGram
    !![4, -1, 0, -2; -1, 8, -2, 1; 0, -2, 8, -2; -2, 1, -2, 16]
    !![16, 2, 1, 2; 2, 8, 2, 0; 1, 2, 8, 1; 2, 0, 1, 4]
    !![1, -1/4, 0, -1/2; 0, 1, -8/31, 2/31; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![4, 31/4, 232/31, 29/2] ![4, 3, 3, 2]
    [1, 0, 2, 0, 4, 2, 6, 4, 6, 2, 8, 4, 16, 6, 12, 8, 20, 4, 18, 4, 22, 12, 18, 4, 30, 10, 20, 12, 28, 0, 34, 4, 34, 14, 24, 12, 50, 12, 32, 20, 52, 16, 44, 12, 44, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g6 : CountedLevelGram 58 45 :=
  checkedGram
    !![6, -2, 2, 1; -2, 6, 0, -3; 2, 0, 8, 0; 1, -3, 0, 16]
    !![12, 4, -3, 0; 4, 12, -1, 2; -3, -1, 8, 0; 0, 2, 0, 4]
    !![1, -1/3, 1/3, 1/6; 0, 1, 1/8, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 16/3, 29/4, 29/2] ![4, 4, 3, 2]
    [1, 0, 0, 4, 4, 2, 2, 4, 6, 2, 8, 6, 22, 2, 14, 2, 20, 2, 20, 14, 22, 2, 18, 4, 26, 6, 26, 14, 24, 2, 42, 12, 36, 10, 20, 12, 54, 8, 16, 16, 50, 14, 56, 18, 44, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 7 → CountedLevelGram 58 45 := ![g0, g1, g2, g3, g4, g5, g6]

private def iso0 : IsoCert g0.G g1.G 58 where
  U := !![456690, -1119479, 5447591, -3474225; -2623025, -3057469, 137490, -1505417; 0, 0, -649659, -2587649; 0, 0, 3035223, 456690]
  V := !![1, 21, 28, 27; -25, -2, -27, -2; 0, 0, 2, 21; 0, 0, 25, 1]
  Y := !![498750269756, 1061998713352, -27702001760, 165968510784; 0, 607291855804, -320161622144, 422166956192; 0, 0, 1919866667172, 506463534896; 0, 0, 0, 1372202209240]
  E₁ := !![490408, 203956, -568055, 2163703; 1272650, -844286, -487129, -1091808; 0, 0, -1137768, -279836; 0, 0, 301512, 1106834]
  E₂ := !![-941842, -1126316, 1243025, -1641578; -106400, 587964, -2155076, 2738269; 0, 0, 1076558, 76124; 0, 0, -227694, -1107492]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 58 where
  U := !![5084259, -1921328, 5277815, 1433531; 1681146, 2255135, 1662331, 5444298; 0, 0, -3437917, 2408181; 0, 0, 0, 4243687]
  V := !![-3, -22, -25, -14; 6, -3, -25, 21; 0, 0, -7, -27; 0, 0, 0, 1]
  Y := !![493229575716, 44085751512, 810351840680, 1382272329784; 0, 489084323720, 264818103344, 1879696911056; 0, 0, 1935511820448, 326079759328; 0, 0, 0, 5154285508276]
  E₁ := !![-461737, -1829133, -2000310, -4355086; 146334, -754321, -1897299, -269256; 0, 0, 414921, 1641930; 0, 0, 0, 73167]
  E₂ := !![-900655, -756017, 578331, -4201574; 439002, -315403, 1941859, 365193; 0, 0, 414921, -2266152; 0, 0, 0, 73167]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 58 where
  U := !![456690, -5622091, 4797775, 5218447; -2623025, -3308060, -837869, -2771102; 0, 0, -1473999, 4526303; 0, 0, -4950967, -1384670]
  V := !![4, 5, -2, -1; 13, 8, -1, 2; 0, 0, -20, 3; 0, 0, 29, -25]
  Y := !![498750269756, 880099307768, 971811313144, 1708158733120; 0, 979012701952, 268181639112, 259125710744; 0, 0, 3691781660752, 3693464111528; 0, 0, 0, 5526791192444]
  E₁ := !![-1228628, -736091, 1036003, -2202909; -922360, -682407, -949146, 1082256; 0, 0, 2771427, -2027234; 0, 0, 1014895, 340756]
  E₂ := !![-194627, -672908, 394840, -11201; -259435, -1716408, 814486, 661644; 0, 0, 252191, -1632415; 0, 0, 1397038, 2859992]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 58 where
  U := !![5407657, 1414560, 934843, 2496726; -4037587, 3536405, -124179, 5015172; 707281, 0, -932944, -3161043; -4950967, 0, 0, 1444454]
  V := !![0, -22, 14, 29; -15, -7, 14, 2; 29, 0, 2, 25; 0, 0, 29, -25]
  Y := !![6500877609064, -2566546172640, -298260105032, -7963360286936; 0, 810744210912, -34813053712, 2585325312416; 0, 0, 121151186828, 802177818552; 0, 0, 0, 3994176969512]
  E₁ := !![101587, -2221903, 2927341, 2079381; -976677, 1104691, 2382329, -4112086; -466472, -268279, -1441969, 1314028; 0, 1877953, -472834, -3098093]
  E₂ := !![-773262, -1341395, -178091, -1943090; -911237, -792642, -451976, -1964186; 594180, 707280, 435251, 1761971; 2487678, 0, -466472, -2203131]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 58 where
  U := !![-3079715, 2756480, 2129780, 1659818; -2623025, 4015341, -2724230, 2657170; 0, 0, 158848, -679923; 0, 0, -2121843, 3536406]
  V := !![15, 14, 10, -2; -27, -1, -20, -2; 0, 0, 2, 7; 0, 0, 29, -28]
  Y := !![498750269756, -1407597282048, 901774494960, -1235977547296; 0, 1052100486480, -1621562564384, 1892630495312; 0, 0, 1550402096192, -3720435418848; 0, 0, 0, 2748693272908]
  E₁ := !![-2079667, -790905, -578146, -533103; -2547579, -702374, -602200, -1659569; 0, 0, -334484, 347410; 0, 0, 1695036, -1963315]
  E₂ := !![-1429622, 1682103, -6213, 831476; 1478885, -1352419, -926088, -705976; 0, 0, -250607, 403362; 0, 0, 1103762, -2047192]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso5 : IsoCert g0.G g6.G 58 where
  U := !![-573989, 486874, 638022, 4640460; -3977102, 4390585, -2925034, 896013; 0, -4950967, -1357008, 4993648; 0, -1414562, 4950967, -707280]
  V := !![-9, 10, 2, -22; 2, 28, -27, 22; 0, 0, -8, -27; 0, 29, 29, -28]
  Y := !![1057172618032, -2437824932880, 848143474184, 133694059304; 0, 4589735277416, 374507338176, -6843374872520; 0, 0, 4144834163652, -4198367530872; 0, 0, 0, 4407587104032]
  E₁ := !![105856, 2456309, 1985786, -2134836; 768536, 1881892, -1329575, 4103046; -170723, 106702, 4988758, -3656969; -48778, -1036532, -378029, -2499873]
  E₂ := !![-596640, 1047283, -2528066, -125113; -1939773, 3904584, 1119579, -2000334; 0, 1341395, -2117587, -359528; -1988551, 402701, -4531143, 3286276]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 6) → IsoCert (grams 0).G (grams i.succ).G 58
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨5, _⟩ => iso5
  | ⟨k + 6, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 6) : SH (Gamma0 58) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 6) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 6) (n : ℕ) (hn : n ≤ 45) :
    coeffLin 58 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 6) (Fin 6) ℤ :=
  !![-1, -1, 0, 1, -1, -1; -1, 0, -1, -1, 0, 0; 1, 0, 1, 1, 1, 0; 2, 0, 1, 0, 0, 1; 0, 1, 1, 0, 2, 0; -2, -1, -2, -1, -2, -2]

private theorem sturm : (Gamma0 58).index ≤ 6 * 15 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 6, ∀ n : Fin (15 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 6, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 58 3 (family i) = ∑ j : Fin 6,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace58 : StrictTraceDelta 58 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]
  let leftInverse : Fin 1 → Fin 6 → Fin 6 → ℤ :=
    ![![![3, 2, 2, 1, 1, 1], ![1, -2, 2, 3, 3, 3], ![2, -4, 0, 0, 4, 2], ![-1, 2, 2, 1, -3, 1], ![-7, 2, -6, -3, -3, -5], ![-2, 0, 0, -2, -2, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 58) (M := 58) (p := 3) (B := 45)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 8)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace58

end Paper60.SectionSeven.Brandt.Eight58
