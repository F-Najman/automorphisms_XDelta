import CheckEightInertBase

/-! # The common inert prime 2 at level 153

The lattice data at level 51 come from the Brandt module at 3.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight153

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 51 24 :=
  checkedGram
    !![2, 1, 0, -1; 1, 8, -3, 1; 0, -3, 8, -4; -1, 1, -4, 28]
    !![28, -4, -1, 1; -4, 8, 3, 0; -1, 3, 8, 1; 1, 0, 1, 2]
    !![1, 1/2, 0, -1/2; 0, 1, -2/5, 1/5; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![2, 15/2, 34/5, 51/2] ![5, 2, 2, 1]
    [1, 2, 0, 0, 8, 8, 4, 4, 4, 2, 4, 8, 0, 10, 16, 2, 28, 24, 0, 10, 40, 4, 20, 16, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 51 24 :=
  checkedGram
    !![4, -1, 1, -1; -1, 4, -1, 1; 1, -1, 14, 3; -1, 1, 3, 14]
    !![14, 3, -1, 1; 3, 14, 1, -1; -1, 1, 4, -1; 1, -1, -1, 4]
    !![1, -1/4, 1/4, -1/4; 0, 1, -1/5, 1/5; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![4, 15/4, 68/5, 51/4] ![3, 3, 1, 1]
    [1, 0, 4, 2, 0, 2, 0, 4, 16, 0, 20, 6, 8, 8, 16, 8, 16, 22, 4, 16, 12, 4, 28, 22, 4]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 51 24 :=
  checkedGram
    !![8, -3, 0, -2; -3, 8, 2, 0; 0, 2, 8, -3; -2, 0, -3, 8]
    !![8, 3, 0, 2; 3, 8, -2, 0; 0, -2, 8, 3; 2, 0, 3, 8]
    !![1, -3/8, 0, -1/4; 0, 1, 16/55, -6/55; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![8, 55/8, 408/55, 51/8] ![2, 2, 2, 2]
    [1, 0, 0, 0, 8, 4, 4, 8, 8, 0, 8, 12, 4, 8, 16, 0, 24, 24, 0, 8, 40, 8, 24, 12, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 51 24 :=
  checkedGram
    !![4, 0, -2, 1; 0, 4, 1, -2; -2, 1, 14, -1; 1, -2, -1, 14]
    !![14, -1, 2, -1; -1, 14, -1, 2; 2, -1, 4, 0; -1, 2, 0, 4]
    !![1, 0, -1/2, 1/4; 0, 1, 1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 51/4, 51/4] ![3, 3, 1, 1]
    [1, 0, 4, 0, 4, 0, 0, 8, 12, 0, 16, 8, 8, 12, 16, 4, 12, 24, 4, 20, 24, 8, 24, 8, 8]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 4 → CountedLevelGram 51 24 := ![g0, g1, g2, g3]

private def iso0 : IsoCert g0.G g1.G 51 where
  U := !![-2799787, -3257319, -501126, 1824868; 0, -1565102, 1398060, 1739202; -668168, 1002252, -43594, 2761106; 0, 2672672, 0, 3195595]
  V := !![14, -17, 0, -14; 0, -11, -3, 0; 17, 0, 14, 0; 0, -17, 0, -11]
  Y := !![188717669613, 563784392583, 37789484229, -173979214956; 0, 2510641038915, -337759027173, 3719192331024; 0, 0, 148220645823, 266921801361; 0, 0, 0, 2786079167127]
  E₁ := !![-935611, 1027532, 54043, 374970; 466020, -242163, 475846, -375122; -197950, -913818, -70923, -412114; 0, -1641657, -157216, -689246]
  E₂ := !![-768569, -1106140, -603584, -956012; 39304, 278615, -298978, -537540; -1116681, -810645, -179009, 1366240; 0, -54758, -466020, -1268980]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 51 where
  U := !![-2, 330258, 2387560, -2719286; 0, 2722086, 1990081, 1525368; 0, 2338588, -1594355, 2770043; 0, 0, 0, 2851996]
  V := !![25, -22, -9, 17; 0, -7, 10, -5; 0, -17, -12, 18; 0, 0, 0, -2]
  Y := !![0, -132651, -265302, 265302; 0, 655402591404, 417655653030, 454260431178; 0, 0, 901571143815, -352712641752; 0, 0, 0, 2449992338460]
  E₁ := !![-1, -841182, -497022, 916928; 0, -1036980, 65488, 375692; 0, 210469, 833689, -900616; 0, 0, 0, -111843]
  E₂ := !![-1, -1425034, 593263, -1529151; 0, 84927, -585767, 54174; 0, -1457618, -288218, -153644; 0, 0, 0, -111843]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 51 where
  U := !![-2799787, -2482166, -436213, -1407024; 0, 871803, -1756652, 1477712; -668168, 584647, 3154590, -1155939; 0, 0, 668168, -1982707]
  V := !![-20, -10, -4, 19; 17, 19, 8, -1; 0, 17, 9, 4; 0, -17, 0, -11]
  Y := !![188717669613, 197658877617, -183651064668, 39845972682; 0, 134813874555, 81518019030, 106044127722; 0, 0, 1307195749098, -1400019612858; 0, 0, 0, 1161822059037]
  E₁ := !![270567, -52147, -246747, -725125; 290601, -753332, -173244, -473593; 456909, 1785666, 700807, 236350; 0, 883625, 117912, 480048]
  E₂ := !![1150361, 756602, 517012, -385967; -1038073, -410890, -318107, -60935; -117912, 393774, 23547, 133075; 0, -290601, 441436, -64928]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 3) → IsoCert (grams 0).G (grams i.succ).G 51
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨k + 3, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 3) : SH (Gamma0 51) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 3) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 3) (n : ℕ) (hn : n ≤ 24) :
    coeffLin 51 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-2, 0, -2; 1, 1, 0; -1, -1, 0]

private theorem sturm : (Gamma0 51).index ≤ 6 * 12 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 3, ∀ n : Fin (12 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 3, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 51 2 (family i) = ∑ j : Fin 3,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace153 : StrictTraceDelta 153 2 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 3]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 4, 6, 9]
  let leftInverse : Fin 2 → Fin 3 → Fin 6 → ℤ :=
    ![![![0, -1, 0, -1, 0, 0], ![-2, -1, 0, 0, 0, 0], ![0, 2, 0, 1, 0, 0]], ![![-2, 0, 0, 0, 0, 2], ![0, -2, -2, -1, -1, 0], ![2, 1, 0, 0, 1, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 153) (M := 51) (p := 2) (B := 24)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace153

end Paper60.SectionSeven.Brandt.Eight153
