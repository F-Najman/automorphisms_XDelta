import CheckEightInertBase

/-! # The common inert prime 5 at level 126

The lattice data at level 63 come from the Brandt module at 7.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight126

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 63 80 :=
  checkedGram
    !![2, 0, 0, 1; 0, 4, -1, 0; 0, -1, 16, 0; 1, 0, 0, 32]
    !![32, 0, 0, -1; 0, 16, 1, 0; 0, 1, 4, 0; -1, 0, 0, 2]
    !![1, 0, 0, 1/2; 0, 1, -1/4, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 63/4, 63/2] ![9, 6, 3, 2]
    [1, 2, 2, 4, 2, 0, 4, 0, 4, 12, 4, 6, 12, 4, 2, 8, 6, 8, 28, 8, 12, 0, 12, 6, 36, 14, 16, 36, 4, 10, 40, 8, 18, 32, 28, 0, 68, 20, 16, 24, 28, 20, 8, 8, 30, 56, 20, 20, 60, 2, 38, 24, 36, 14, 100, 8, 4, 48, 32, 16, 88, 12, 28, 8, 50, 24, 64, 24, 44, 48, 0, 18, 156, 28, 40, 60, 40, 6, 88, 16, 72]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 63 80 :=
  checkedGram
    !![4, 0, -2, -1; 0, 8, -3, 4; -2, -3, 10, -1; -1, 4, -1, 18]
    !![18, 1, 4, 1; 1, 10, 3, -2; 4, 3, 8, 0; 1, -2, 0, 4]
    !![1, 0, -1/2, -1/4; 0, 1, -3/8, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 63/8, 63/4] ![6, 5, 4, 3]
    [1, 0, 2, 0, 2, 4, 8, 0, 2, 8, 8, 0, 16, 4, 0, 16, 12, 12, 32, 8, 12, 4, 10, 8, 24, 8, 12, 32, 2, 12, 32, 12, 26, 16, 16, 0, 72, 12, 24, 32, 28, 12, 4, 16, 32, 64, 26, 16, 64, 0, 30, 48, 32, 12, 104, 28, 8, 32, 30, 8, 80, 24, 32, 12, 42, 24, 80, 24, 36, 48, 8, 24, 144, 20, 44, 64, 48, 8, 80, 24, 60]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 63 80 :=
  checkedGram
    !![6, 2, -2, -1; 2, 8, -3, -2; -2, -3, 10, -2; -1, -2, -2, 12]
    !![12, -2, 2, 1; -2, 10, 3, 2; 2, 3, 8, 2; 1, 2, 2, 6]
    !![1, 1/3, -1/3, -1/6; 0, 1, -7/22, -5/22; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![6, 22/3, 189/22, 21/2] ![5, 5, 4, 3]
    [1, 0, 0, 2, 2, 4, 6, 0, 6, 10, 8, 2, 14, 4, 0, 12, 12, 4, 30, 8, 16, 2, 10, 10, 30, 8, 12, 34, 2, 10, 36, 12, 24, 24, 16, 4, 70, 12, 24, 28, 28, 8, 6, 16, 26, 60, 26, 12, 62, 0, 24, 36, 32, 22, 102, 28, 6, 40, 30, 24, 84, 24, 36, 10, 42, 32, 72, 24, 40, 48, 8, 30, 150, 20, 36, 62, 48, 2, 84, 24, 52]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 63 80 :=
  checkedGram
    !![4, 0, 0, 1; 0, 8, 1, 0; 0, 1, 8, 0; 1, 0, 0, 16]
    !![16, 0, 0, -1; 0, 8, -1, 0; 0, -1, 8, 0; -1, 0, 0, 4]
    !![1, 0, 0, 1/4; 0, 1, 1/8, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 63/8, 63/4] ![6, 4, 4, 3]
    [1, 0, 2, 0, 4, 0, 8, 2, 4, 8, 0, 6, 16, 8, 2, 16, 8, 8, 32, 0, 12, 4, 20, 6, 24, 16, 16, 32, 2, 10, 32, 8, 18, 16, 16, 0, 72, 8, 16, 32, 40, 20, 4, 16, 30, 64, 20, 20, 64, 0, 38, 48, 32, 14, 104, 24, 4, 32, 28, 16, 80, 16, 28, 12, 36, 24, 80, 16, 44, 48, 4, 18, 144, 40, 40, 64, 48, 6, 80, 48, 72]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 63 80 :=
  checkedGram
    !![6, -2, 0, 1; -2, 6, 1, 0; 0, 1, 12, 4; 1, 0, 4, 12]
    !![12, 4, 0, -1; 4, 12, -1, 0; 0, -1, 6, -2; -1, 0, -2, 6]
    !![1, -1/3, 0, 1/6; 0, 1, 3/16, 1/16; 0, 0, 1, 1/3; 0, 0, 0, 1]
    ![6, 16/3, 189/16, 21/2] ![5, 5, 3, 3]
    [1, 0, 0, 4, 2, 0, 4, 0, 8, 12, 8, 8, 12, 4, 2, 8, 12, 0, 28, 8, 16, 0, 10, 8, 36, 8, 16, 36, 2, 8, 40, 12, 16, 32, 16, 4, 68, 12, 16, 24, 28, 16, 8, 16, 24, 56, 26, 16, 60, 0, 32, 24, 32, 24, 100, 28, 2, 48, 30, 32, 88, 24, 32, 8, 42, 32, 64, 24, 48, 48, 8, 24, 156, 20, 32, 60, 48, 0, 88, 24, 64]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 63 80 :=
  checkedGram
    !![2, 1, -1, 1; 1, 12, -3, -3; -1, -3, 12, 3; 1, -3, 3, 18]
    !![36, -3, 3, -3; -3, 6, 1, 1; 3, 1, 6, -1; -3, 1, -1, 4]
    !![1, 1/2, -1/2, 1/2; 0, 1, -5/23, -7/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 252/23, 63/4] ![9, 3, 3, 3]
    [1, 2, 0, 0, 2, 0, 8, 0, 8, 8, 4, 8, 16, 4, 2, 16, 6, 0, 32, 8, 16, 4, 12, 8, 24, 14, 16, 32, 4, 8, 32, 8, 16, 16, 28, 4, 72, 20, 16, 32, 28, 16, 4, 8, 24, 64, 20, 16, 64, 2, 32, 48, 36, 24, 104, 8, 2, 32, 32, 32, 80, 12, 32, 12, 50, 32, 80, 24, 48, 48, 0, 24, 144, 28, 32, 64, 40, 0, 80, 16, 64]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 63 80 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 63 where
  U := !![-120285, 261709, 188596, 190997; 160867, -120285, -196223, 231579; 0, 0, 231579, 160867; 0, 0, 276115, 231579]
  V := !![-9, 28, -9, 26; -14, -9, 13, -19; 0, 0, -18, 7; 0, 0, 28, -18]
  Y := !![1051188327, -2227918770, -3842851950, 783045333; 0, 1546485129, 4654643427, 1087389576; 0, 0, 29507194458, 41378407308; 0, 0, 0, 19298442240]
  E₁ := !![-40974, -90847, 102190, -162185; 3749, 88680, 111186, 14698; 0, 0, 5331, -20231; 0, 0, 24034, -35486]
  E₂ := !![88680, -90847, -33283, 148230; 3749, -40974, -49365, -112173; 0, 0, -35486, -20231; 0, 0, 24034, 5331]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 63 where
  U := !![160987, -185654, 155305, -57226; -174425, -189297, -215763, 156629; 0, 0, 222584, 284920; 0, 0, 211720, 10449]
  V := !![-27, 7, 25, 22; -23, 23, 15, 8; 0, 0, 27, 25; 0, 0, 22, 13]
  Y := !![1377221832, 1147567554, 4340482524, -1211524020; 0, 1684668510, 1722777525, -719913096; 0, 0, 20820450546, 15058024821; 0, 0, 0, 10449167778]
  E₁ := !![-1216, -49891, 66256, 82463; 143862, -88489, -152061, -138248; 0, 0, 194889, 147120; 0, 0, 94386, 86172]
  E₂ := !![-88375, 58533, 71728, 158641; -122452, -1330, -55588, 147239; 0, 0, 179409, 126255; 0, 0, 121416, 101652]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 63 where
  U := !![-120285, 261709, 259308, 0; 160867, -120285, -175932, -211288; 0, 0, 231579, 160867; 0, 0, 276115, 231579]
  V := !![-9, 28, -14, 0; -14, -9, -27, 0; 0, 0, -18, 7; 0, 0, 28, -18]
  Y := !![1051188327, -2227918770, -3905623008, -3010964103; 0, 1546485129, 5087169171, 2882782602; 0, 0, 30005528868, 46479106800; 0, 0, 0, 18862878888]
  E₁ := !![-40974, -90847, -159519, 28812; 3749, 88680, -27837, 40820; 0, 0, 5331, -20231; 0, 0, 24034, -35486]
  E₂ := !![88680, -90847, -166698, -129654; 3749, -40974, -131739, -38759; 0, 0, -35486, -20231; 0, 0, 24034, 5331]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 63 where
  U := !![-211168, 198773, 202108, 250114; -49573, -37178, -12035, -156364; 0, 0, -153724, 150322; 0, 0, -137281, 101804]
  V := !![4, 4, -2, 4; 4, -4, 2, 4; 0, 0, -8, -8; 0, 0, 8, -8]
  Y := !![785823633, -1215506250, -977813424, -1407496041; 0, 671033538, 779905854, 2357294940; 0, 0, 7970275908, -11814517008; 0, 0, 0, 8047975698]
  E₁ := !![-787, -26028, 19110, -58212; -5508, -787, -17934, 15876; 0, 0, 38609, 432; 0, 0, 30360, 4505]
  E₂ := !![-16555, 10260, 8232, 7644; -10260, 14981, 0, 37044; 0, 0, 36953, -32016; 0, 0, -2088, 6161]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 63 where
  U := !![1, -291721, 13205, -185418; 0, -151211, 199253, -101377; 0, 0, 31347, 272890; 0, 0, -26411, -212606]
  V := !![1, -20, 20, 14; 0, -23, 24, -29; 0, 0, 29, -20; 0, 0, 28, -18]
  Y := !![0, -9261, 0, -9261; 0, 2076677379, -1837725057, 4329897201; 0, 0, 1460394873, 2884931154; 0, 0, 0, 22872901149]
  E₁ := !![0, 106501, -187461, 183069; 0, 55204, -10941, 35315; 0, 0, 135714, -87920; 0, 0, -106649, 69129]
  E₂ := !![0, 43373, -58963, 68626; 0, 55204, -48644, 238835; 0, 0, 22814, 193110; 0, 0, 21478, 182029]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 63
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 63) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 80) :
    coeffLin 63 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![0, -2, -2, 0, -4; -4, -2, 0, -4, 4; 0, 2, 0, 2, 2; 2, 0, 2, 2, -2; 0, 0, 0, 0, -2]

private theorem sturm : (Gamma0 63).index ≤ 6 * 16 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (16 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 5 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 63 5 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace126 : StrictTraceDelta 126 5 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 10 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 8, 10, 11]
  let leftInverse : Fin 2 → Fin 5 → Fin 10 → ℤ :=
    ![![![-4, 0, -2, 0, -7, 0, -8, 0, 0, -4], ![4, 0, 2, 0, 10, 0, 8, 0, 0, 4], ![0, 0, 0, 0, 0, 0, 6, 0, 0, 0], ![-6, 0, 0, 0, -3, 0, -6, 0, 0, 0], ![2, 0, -2, 0, 2, 0, -2, 0, 0, 2]], ![![-2, -4, -2, 4, 14, -2, -8, -8, -1, 12], ![8, 4, 2, -4, -14, 2, 20, 8, 4, -12], ![0, 0, 0, 0, -15, 0, 0, 6, 0, -12], ![-6, -6, 0, 0, 6, 0, -12, -6, -3, 6], ![-2, 2, -2, -2, 8, -2, -2, -2, -1, 6]]]
  exact fixedTrace_of_degeneracy_scaled (N := 126) (M := 63) (p := 5) (B := 80)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 12)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace126

end Paper60.SectionSeven.Brandt.Eight126
