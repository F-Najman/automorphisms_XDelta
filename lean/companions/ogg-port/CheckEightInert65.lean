import CheckEightInertBase

/-! # The common inert prime 2 at level 65

The lattice data at level 65 come from the Brandt module at 5.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight65

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 65 28 :=
  checkedGram
    !![2, 0, 1, 0; 0, 6, -2, 3; 1, -2, 12, -1; 0, 3, -1, 34]
    !![34, -1, -3, 0; -1, 12, 2, -1; -3, 2, 6, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, -1/3, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 6, 65/6, 65/2] ![5, 3, 2, 1]
    [1, 2, 0, 2, 6, 0, 4, 8, 4, 6, 0, 4, 10, 12, 4, 0, 10, 8, 12, 8, 4, 12, 14, 14, 32, 2, 36, 24, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 65 28 :=
  checkedGram
    !![4, 2, 0, -1; 2, 4, -1, -1; 0, -1, 22, 11; -1, -1, 11, 22]
    !![22, -11, -1, 1; -11, 22, 1, 0; -1, 1, 4, -2; 1, 0, -2, 4]
    !![1, 1/2, 0, -1/4; 0, 1, -1/3, -1/6; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 3, 65/3, 65/4] ![4, 4, 1, 1]
    [1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 6, 12, 12, 24, 6, 12, 12, 18, 18, 0, 12, 12, 12, 18, 0, 36, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 65 28 :=
  checkedGram
    !![4, -1, 0, -2; -1, 6, 2, 1; 0, 2, 12, 3; -2, 1, 3, 18]
    !![18, 3, -1, 2; 3, 12, -2, 0; -1, -2, 6, -1; 2, 0, -1, 4]
    !![1, -1/4, 0, -1/2; 0, 1, 8/23, 2/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![4, 23/4, 260/23, 65/4] ![3, 3, 2, 1]
    [1, 0, 2, 2, 2, 0, 4, 2, 8, 6, 2, 4, 14, 12, 14, 2, 12, 8, 16, 8, 2, 16, 18, 10, 24, 0, 34, 16, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 65 28 :=
  checkedGram
    !![8, -3, 3, 3; -3, 8, 2, 2; 3, 2, 12, -1; 3, 2, -1, 12]
    !![16, 9, -6, -6; 9, 14, -5, -5; -6, -5, 8, 3; -6, -5, 3, 8]
    !![1, -3/8, 3/8, 3/8; 0, 1, 5/11, 5/11; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![8, 55/8, 104/11, 65/8] ![3, 3, 2, 2]
    [1, 0, 0, 0, 4, 2, 10, 4, 4, 4, 0, 10, 8, 10, 4, 2, 20, 8, 24, 10, 6, 8, 8, 8, 26, 0, 36, 16, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 65 28 :=
  checkedGram
    !![6, 3, -2, 2; 3, 6, -3, -1; -2, -3, 16, -7; 2, -1, -7, 16]
    !![16, -9, -1, -3; -9, 18, 4, 4; -1, 4, 6, 3; -3, 4, 3, 6]
    !![1, 1/2, -1/3, 1/3; 0, 1, -4/9, -4/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 9/2, 130/9, 65/6] ![3, 3, 2, 2]
    [1, 0, 0, 6, 0, 0, 0, 0, 12, 12, 6, 0, 18, 12, 12, 0, 12, 0, 12, 0, 0, 24, 30, 6, 24, 0, 30, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 65 28 :=
  checkedGram
    !![2, -1, 1, 1; -1, 12, -2, 2; 1, -2, 12, 3; 1, 2, 3, 18]
    !![36, 3, -2, -2; 3, 6, 1, -1; -2, 1, 6, -1; -2, -1, -1, 4]
    !![1, -1/2, 1/2, 1/2; 0, 1, -3/23, 5/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 260/23, 65/4] ![5, 2, 2, 1]
    [1, 2, 0, 0, 2, 0, 8, 0, 8, 6, 2, 8, 12, 10, 12, 4, 14, 8, 16, 4, 4, 20, 12, 4, 20, 2, 36, 20, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 65 28 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 65 where
  U := !![2150000, -4274742, -3091961, -5007664; -8333922, -3091961, 1606789, -2407211; 0, 0, -2150000, 4773367; 0, 0, -5363578, 5855086]
  V := !![24, 17, 10, 3; 12, -5, -24, 11; 0, 0, 16, -27; 0, 0, -27, 5]
  Y := !![3276696426250, 2095808926250, 0, 650355116125; 0, 722370579125, 650355116125, 650355116125; 0, 0, 7850258609375, -17041096410000; 0, 0, 0, 10627865566500]
  E₁ := !![4663, 891134, 3228144, 274961; -3647964, -1941798, 1254941, -1760503; 0, 0, -2512014, 1260259; 0, 0, -3752378, 2678339]
  E₂ := !![-1385795, -2387033, -1299729, -1473963; 1037994, -551340, -808259, -1510935; 0, 0, 1698717, -1257130; 0, 0, 480494, -1532392]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 65 where
  U := !![2150000, -8262509, -2032639, 4074688; -8333922, -5921832, 729757, 6950783; 0, 0, 6452500, -777258; 0, 0, -8418264, -5925816]
  V := !![-31, 2, 7, 32; 16, 15, -2, 24; 0, 0, 13, -4; 0, 0, -27, 5]
  Y := !![3276696426250, 4008980418625, 4410197382500, -3023276870250; 0, 2668820579750, 2774191446000, -3258629671375; 0, 0, 22671315904250, 22034846926625; 0, 0, 0, 9870661277750]
  E₁ := !![-3059233, -1840579, -1613321, -1553788; 2516958, -1623005, -3456586, -5799609; 0, 0, 1613361, -456866; 0, 0, 777840, 62215]
  E₂ := !![-1281813, 3758371, -2457625, -4730472; -1393982, -3400425, -3638757, 442949; 0, 0, 1808547, 209214; 0, 0, -3327828, -132971]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 65 where
  U := !![-2, -5990669, 6642968, -3592017; 0, -5266141, 4399963, -547324; 0, 3056027, -4360625, -1741280; 0, 0, 0, -411938]
  V := !![32, 18, -12, -22; 0, -30, -17, -30; 0, -13, -29, 9; 0, 0, 0, -2]
  Y := !![0, 274625, -274625, 274625; 0, 2907691327125, -6229643756375, -173835153375; 0, 0, 3472369759625, 559329286750; 0, 0, 0, 602863116375]
  E₁ := !![-1, 1436330, -1396995, 3795244; 0, 1550534, -585762, 3056593; 0, -538349, 1146241, -1960675; 0, 0, 0, 12675]
  E₂ := !![-1, -4971758, 5293874, -1459052; 0, 1631258, -890281, 898148; 0, -310230, 1065517, 829306; 0, 0, 0, 12675]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 65 where
  U := !![-3788750, -5435939, 1421459, -3594479; 8311251, -6664062, -1916750, -8031562; 0, 0, 4814375, 3844376; 0, 0, 5169541, -7867083]
  V := !![-23, -29, -24, -23; 26, -20, 22, -29; 0, 0, 28, -24; 0, 0, 26, 30]
  Y := !![3409004709500, -4478912676875, -1165015548125, -9967711281125; 0, 2504286151250, -64128782250, 8428252509625; 0, 0, 8878573522000, -16301450270625; 0, 0, 0, 24846055351000]
  E₁ := !![-833741, 3362962, -1266404, 1582063; -5606529, -1657616, -9362600, -2966859; 0, 0, 3611635, -3288; 0, 0, -919954, -5539715]
  E₂ := !![-2367462, 4896683, -3254650, 6219480; -4072808, -123895, 481423, 5844561; 0, 0, 165131, 4560808; 0, 0, 4311692, -2093211]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 65 where
  U := !![1, 8925312, 5699063, -8536683; 0, -5619077, 6575479, -1622173; 0, 0, 6452500, -777258; 0, 0, -8418264, -5925816]
  V := !![1, 31, -8, -7; 0, -3, -31, -13; 0, 0, 13, -4; 0, 0, -27, 5]
  Y := !![0, 274625, 274625, -274625; 0, 2682819589125, 2339330448000, -207289147000; 0, 0, 22414055992250, 21569492117875; 0, 0, 0, 10918458637125]
  E₁ := !![0, -411937, 429132, -2792442; 0, 259342, 4668789, 594388; 0, 0, 1613361, -456866; 0, 0, 777840, 62215]
  E₂ := !![0, -2542555, 3336104, -171158; 0, 259342, -1697177, 1630725; 0, 0, 1808547, 209214; 0, 0, -3327828, -132971]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 65
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 65) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 28) :
    coeffLin 65 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, -1, -1, -1, 0; -2, -1, 0, -2, -2; 0, 1, 0, 3, 1; 0, 0, 1, 0, 1; 0, 0, 0, 0, -1]

private theorem sturm : (Gamma0 65).index ≤ 6 * 14 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (14 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 65 2 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace65 : StrictTraceDelta 65 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![7, 5, 2, -1, 8], ![-21, -6, -6, 3, -24], ![0, 0, 0, 0, 9], ![5, 1, 4, -2, 7], ![3, -3, -3, -3, -3]]]
  exact fixedTrace_of_degeneracy_scaled (N := 65) (M := 65) (p := 2) (B := 28)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 18)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace65

end Paper60.SectionSeven.Brandt.Eight65
