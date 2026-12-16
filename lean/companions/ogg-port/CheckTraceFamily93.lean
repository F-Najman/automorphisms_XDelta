import CheckEightInertBase

/-! # Trace certificate at prime 2 for level 93

The lattice data at level 93 come from the Brandt module at 3.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight93

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 93 44 :=
  checkedGram
    !![2, 1, 0, 0; 1, 8, -3, -3; 0, -3, 26, -5; 0, -3, -5, 26]
    !![50, -7, -1, -1; -7, 14, 2, 2; -1, 2, 4, 1; -1, 2, 1, 4]
    !![1, 1/2, 0, 0; 0, 1, -2/5, -2/5; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![2, 15/2, 124/5, 93/4] ![6, 3, 1, 1]
    [1, 2, 0, 0, 6, 0, 4, 0, 0, 2, 4, 0, 0, 4, 16, 2, 18, 8, 0, 8, 16, 6, 24, 8, 10, 14, 24, 0, 4, 8, 4, 22, 12, 8, 20, 20, 6, 20, 32, 8, 32, 8, 0, 16, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 93 44 :=
  checkedGram
    !![4, -1, 2, -1; -1, 4, -2, 1; 2, -2, 14, -7; -1, 1, -7, 50]
    !![26, 5, -3, 0; 5, 26, 3, 0; -3, 3, 8, 1; 0, 0, 1, 2]
    !![1, -1/4, 1/2, -1/4; 0, 1, -2/5, 1/5; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 15/4, 62/5, 93/2] ![4, 4, 2, 1]
    [1, 0, 4, 2, 0, 2, 0, 6, 10, 0, 4, 8, 6, 8, 0, 0, 2, 8, 4, 14, 10, 0, 4, 4, 0, 14, 12, 2, 34, 8, 4, 24, 30, 0, 28, 22, 0, 12, 24, 4, 38, 14, 16, 16, 52]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 93 44 :=
  checkedGram
    !![8, 3, -2, 3; 3, 8, -3, 4; -2, -3, 8, 0; 3, 4, 0, 26]
    !![14, -4, 2, -1; -4, 16, 5, -2; 2, 5, 14, -1; -1, -2, -1, 4]
    !![1, 3/8, -1/4, 3/8; 0, 1, -18/55, 23/55; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![8, 55/8, 372/55, 93/4] ![3, 3, 3, 1]
    [1, 0, 0, 0, 6, 4, 2, 0, 2, 0, 6, 4, 0, 4, 14, 0, 14, 12, 0, 8, 14, 4, 20, 12, 10, 4, 20, 0, 14, 8, 8, 24, 20, 8, 16, 16, 6, 20, 22, 8, 36, 12, 4, 20, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 93 44 :=
  checkedGram
    !![4, 1, -1, -2; 1, 14, -2, -5; -1, -2, 14, -4; -2, -5, -4, 16]
    !![26, 0, 3, 4; 0, 8, 2, 3; 3, 2, 8, 3; 4, 3, 3, 8]
    !![1, 1/4, -1/4, -1/2; 0, 1, -7/55, -18/55; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![4, 55/4, 744/55, 93/8] ![4, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 0, 4, 10, 0, 8, 8, 6, 8, 4, 4, 8, 4, 2, 4, 20, 0, 8, 8, 2, 20, 12, 0, 32, 12, 6, 24, 26, 4, 24, 16, 0, 8, 20, 4, 32, 24, 14, 8, 40]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 93 44 :=
  checkedGram
    !![8, -1, -1, 4; -1, 10, -2, 1; -1, -2, 10, -2; 4, 1, -2, 14]
    !![14, 2, 1, -4; 2, 10, 2, -1; 1, 2, 10, 1; -4, -1, 1, 8]
    !![1, -1/8, -1/8, 1/2; 0, 1, -17/79, 12/79; 0, 0, 1, -1/8; 0, 0, 0, 1]
    ![8, 79/8, 744/79, 93/8] ![3, 3, 3, 2]
    [1, 0, 0, 0, 2, 4, 0, 4, 6, 0, 10, 4, 2, 4, 10, 4, 14, 4, 0, 4, 18, 4, 12, 12, 6, 8, 12, 0, 22, 16, 10, 24, 28, 4, 16, 16, 2, 12, 18, 4, 32, 20, 10, 20, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 93 44 :=
  checkedGram
    !![10, -5, -4, -2; -5, 10, 2, 4; -4, 2, 14, 7; -2, 4, 7, 14]
    !![14, 7, 4, -2; 7, 14, 2, -4; 4, 2, 10, -5; -2, -4, -5, 10]
    !![1, -1/2, -2/5, -1/5; 0, 1, 0, 2/5; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 15/2, 62/5, 93/10] ![3, 3, 3, 3]
    [1, 0, 0, 0, 0, 6, 0, 6, 6, 0, 12, 0, 0, 0, 12, 6, 18, 0, 0, 6, 18, 6, 12, 12, 6, 6, 12, 0, 18, 24, 12, 24, 30, 0, 12, 18, 0, 12, 12, 0, 30, 18, 12, 24, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 93 44 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 93 where
  U := !![-24401596, 36017319, -7028527, -5907832; 0, -12734269, 5355315, -21236067; -18470420, 34170277, 19586199, -15326086; 0, -31399714, 0, -10155964]
  V := !![27, -31, -41, 17; 0, 8, 6, -21; -31, 0, 23, 35; 0, 31, 0, 35]
  Y := !![54091089054198, -230775254033571, -95664702082266, 65074554127989; 0, 375848555699736, 219464246745810, -61770387486537; 0, 0, 51600607540875, -63032640795927; 0, 0, 0, 42548333645025]
  E₁ := !![-4741492, 9262852, 11343153, -17461972; -1785105, -8174110, 502867, -3101147; -11891113, 3987490, 15191306, -9488914; 0, -6086372, -2025788, 3268121]
  E₂ := !![1058539, -6102651, -12460421, 10263707; -1191640, 8199371, 1724298, -522256; 3565912, -15372156, 7186741, -5643182; 0, -16061853, 1785105, -10900826]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 93 where
  U := !![7388170, 20905350, 2363232, 16711221; 0, 1133028, -8420549, 9521286; 0, -10158731, -16136418, -15749415; 0, 0, 0, 1]
  V := !![16, -45, 33, 18; 0, -24, -38, 21; 0, 31, -18, 12; 0, 0, 0, 1]
  Y := !![586936085472, 3411565192449, -293468042736, 3411565192449; 0, 19806268787253, 42036691005252, 59210140068819; 0, 0, 34910398467054, 64409169104307; 0, 0, 0, 48122944311951]
  E₁ := !![1271083, -8182106, -6377762, 6635155; 0, -3099244, 1166826, -728298; 0, -2757198, 7274057, -4545374; 0, 0, 0, 0]
  E₂ := !![1271083, -556331, -1244789, -7320527; 0, 3858485, 8766420, 3978139; 0, 2343882, 316328, 6222036; 0, 0, 0, 0]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 93 where
  U := !![-24401596, 25536243, -1273744, -35722414; 0, -11556108, -23116075, -12205533; -18470420, -3694084, -35986347, 28188945; 0, 0, 10158731, 2575538]
  V := !![-4, -9, -27, -17; -31, -3, 5, -26; 0, -31, 21, 15; 0, 31, 0, 23]
  Y := !![54091089054198, 1821636145827, 188873954007273, -128327616090054; 0, 10112992341462, 42890671201653, -24983841599766; 0, 0, 219162125430468, -239631928415946; 0, 0, 0, 145029403882890]
  E₁ := !![-7462550, -9945195, 8169631, -11718676; 3852036, 4009625, -5841055, -3516232; 2025788, 23298388, -2962176, 5576278; 0, -2527731, 2293907, 2275466]
  E₂ := !![6411911, 1092476, 10882501, -5937056; 7140832, -8337910, -3604564, 13096690; -4170740, 3017888, 1217914, 10849166; 0, -3852036, -5192984, -3431550]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 93 where
  U := !![7388170, 2224888, -4374279, 34064551; 0, 31105782, -30501085, 14064269; 0, -24011546, -23226552, 26799079; 0, 0, -12005773, -23283050]
  V := !![16, 27, -40, -42; 0, -34, -23, 16; 0, 31, -18, 19; 0, 31, 0, 23]
  Y := !![586936085472, 2824629106977, -3118097149713, 6529662342162; 0, 147100385872575, 68130487351314, -151598453174271; 0, 0, 87555164351625, -140141644114905; 0, 0, 0, 234257584141809]
  E₁ := !![1271083, 11228310, -2881314, 4577080; 0, -16850945, -1789392, 2598388; 0, 9969257, 10433801, -2248499; 0, -11762941, 2323698, -8210966]
  E₂ := !![1271083, 19741034, 5804159, 8932183; 0, -5433667, 14829626, -15775191; 0, 15015990, -8124359, -5255581; 0, 10368594, -13136198, -1070084]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 93 where
  U := !![16599917, 36029049, 7543805, -2853716; 0, -13852814, 18362619, -14970054; -24011546, -15699857, -35825061, 35580289; 0, 0, 0, 7340902]
  V := !![-36, 29, 40, -7; 0, 1, 12, 3; -31, 31, 23, 14; 0, 0, 0, 7]
  Y := !![83556598725144, 105051013374861, 260683959585375, -244656519766272; 0, 44284306574709, 140487955999470, -128121189127002; 0, 0, 217229644063899, -410830374633534; 0, 0, 0, 201364624836378]
  E₁ := !![-8940376, 8078329, 13654331, 833602; -6120873, 5971918, 2753833, 1190622; 21236479, -19597974, -21213296, -1414060; 0, 0, 0, 552541]
  E₂ := !![-16753321, -25019050, -12602833, 11187392; -3098264, -2174743, -4425141, 4666840; -11471645, -20510048, -5253690, 5865729; 0, 0, 0, 552541]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 93
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 93) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 44) :
    coeffLin 93 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-2, -1, -2, -2, -2; 1, 0, 1, 1, 0; -1, 0, -1, 0, -1; 0, 1, 1, 0, 3; 0, 0, 0, 1, 0]

private theorem sturm : (Gamma0 93).index ≤ 6 * 22 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (22 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 93 2 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace93 : StrictTraceDelta 93 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![0, 0, 2, 0, 0], ![0, 3, -4, 1, 1], ![0, 2, -4, 0, 0], ![-6, -9, 12, -1, -3], ![4, 4, -6, 0, 2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 93) (M := 93) (p := 2) (B := 44)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace93

end Paper60.SectionSeven.Brandt.Eight93
