import CheckEightInertBase

/-! # The common inert prime 2 at level 85

The lattice data at level 85 come from the Brandt module at 5.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight85

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 85 36 :=
  checkedGram
    !![2, 0, -1, 0; 0, 16, 5, 1; -1, 5, 18, -5; 0, 1, -5, 16]
    !![44, -1, 3, 1; -1, 6, -2, -1; 3, -2, 6, 2; 1, -1, 2, 6]
    !![1, 0, -1/2, 0; 0, 1, 5/16, 1/16; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![2, 16, 255/16, 85/6] ![6, 2, 2, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 4, 14, 0, 4, 16, 0, 12, 6, 10, 10, 12, 4, 4, 8, 8, 0, 28, 2, 16, 0, 16, 4, 2, 16, 28, 32, 36, 2, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 85 36 :=
  checkedGram
    !![4, 0, 1, -1; 0, 8, 3, -2; 1, 3, 12, -1; -1, -2, -1, 22]
    !![22, 1, -2, 1; 1, 12, -3, 1; -2, -3, 8, 0; 1, 1, 0, 4]
    !![1, 0, 1/4, -1/4; 0, 1, 3/8, -1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 8, 85/8, 85/4] ![4, 3, 2, 1]
    [1, 0, 2, 0, 2, 0, 6, 4, 4, 2, 2, 2, 8, 6, 6, 0, 12, 12, 16, 8, 2, 14, 16, 12, 18, 0, 10, 12, 20, 12, 6, 10, 18, 10, 34, 4, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 85 36 :=
  checkedGram
    !![6, -2, 2, -3; -2, 6, -1, 1; 2, -1, 6, -1; -3, 1, -1, 44]
    !![18, 5, -5, 1; 5, 16, 1, 0; -5, 1, 16, 0; 1, 0, 0, 2]
    !![1, -1/3, 1/3, -1/2; 0, 1, -1/16, 0; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 16/3, 85/16, 85/2] ![3, 3, 3, 1]
    [1, 0, 0, 6, 4, 2, 2, 2, 8, 0, 0, 10, 6, 4, 10, 0, 4, 12, 4, 8, 2, 4, 6, 6, 18, 0, 20, 32, 18, 12, 0, 10, 20, 16, 36, 0, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 85 36 :=
  checkedGram
    !![4, 1, -1, -2; 1, 12, 3, -3; -1, 3, 12, -2; -2, -3, -2, 16]
    !![24, -2, 3, 3; -2, 8, -2, 1; 3, -2, 8, 1; 3, 1, 1, 6]
    !![1, 1/4, -1/4, -1/2; 0, 1, 13/47, -10/47; 0, 0, 1, -1/6; 0, 0, 0, 1]
    ![4, 47/4, 510/47, 85/6] ![4, 2, 2, 2]
    [1, 0, 2, 0, 0, 0, 4, 4, 6, 8, 0, 4, 12, 4, 4, 2, 12, 12, 14, 4, 4, 12, 8, 8, 20, 0, 16, 4, 24, 8, 6, 12, 22, 16, 34, 2, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 85 36 :=
  checkedGram
    !![6, -1, -1, -3; -1, 8, -2, -2; -1, -2, 8, 3; -3, -2, 3, 24]
    !![16, 3, 2, 2; 3, 12, 3, 1; 2, 3, 12, -1; 2, 1, -1, 4]
    !![1, -1/6, -1/6, -1/2; 0, 1, -13/47, -15/47; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![6, 47/6, 340/47, 85/4] ![3, 3, 3, 1]
    [1, 0, 0, 2, 4, 0, 6, 2, 4, 0, 2, 2, 6, 8, 10, 0, 12, 12, 16, 8, 0, 12, 18, 10, 18, 0, 12, 20, 14, 12, 4, 6, 20, 12, 36, 4, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 85 36 :=
  checkedGram
    !![2, 0, -1, 1; 0, 4, -1, 2; -1, -1, 22, -1; 1, 2, -1, 44]
    !![44, 1, 2, -1; 1, 22, 1, -1; 2, 1, 4, 0; -1, -1, 0, 2]
    !![1, 0, -1/2, 1/2; 0, 1, -1/4, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 85/4, 85/2] ![6, 4, 1, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 2, 6, 0, 8, 8, 4, 8, 0, 6, 12, 10, 8, 4, 4, 12, 12, 16, 2, 16, 12, 20, 4, 0, 4, 26, 24, 36, 4, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 85 36 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 85 where
  U := !![15741875, -21882502, -10003243, 14894481; -20629687, 18229375, 3402007, 3276785; 0, 0, -11465547, 618336; 0, 0, -22447500, 6281633]
  V := !![-20, 17, 17, 1; 17, 40, 17, 2; 0, 0, 37, -39; 0, 0, -20, -18]
  Y := !![42970335461875, -78894165054500, 4569062364375, -9597093504000; 0, 36909703493000, -3236378565750, 5744508668625; 0, 0, 43928848865250, -25016405825875; 0, 0, 0, 7399296730875]
  E₁ := !![-8080471, -7149273, -9087062, 1105914; 8499919, 4452592, 229803, -2068604; 0, 0, -5136376, 5129721; 0, 0, -11249296, 8969213]
  E₂ := !![-7829908, 8794699, 476908, -2651658; -6559713, 4202029, -3220990, 4792383; 0, 0, 5308556, -2613003; 0, 0, 7451364, -1475719]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 85 where
  U := !![24891875, 10390906, -20119625, 16393328; -4492004, -7605582, 18162916, 9574547; 0, 0, -21872418, 5477906; 0, 0, 12703496, 11955625]
  V := !![-3, 21, 42, -25; 26, -35, 42, 31; 0, 0, 35, 21; 0, 0, 26, 3]
  Y := !![9188591064750, 12516789915750, -15628239489250, -2177824199875; 0, 6714469976125, -19599246048375, -13889413947875; 0, 0, 92167059529000, 42513384701375; 0, 0, 0, 27942724961625]
  E₁ := !![2299858, 1871149, 14163723, -7923658; -2167872, 2021921, 4429902, 3372611; 0, 0, -7330695, -5210436; 0, 0, 8887866, 3560474]
  E₂ := !![-1988326, -2245764, -9346457, 977258; 9463634, 6310105, -19807594, 8138986; 0, 0, -5867779, 5209351; 0, 0, -6242028, 2097558]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 85 where
  U := !![15741875, 3872828, -2536380, -13825512; -20629687, -11532578, -684302, 24633490; 0, 0, 10607391, -21931669; 0, 0, 0, 1]
  V := !![-3, -13, -41, -30; 17, 35, 40, 4; 0, 0, 6, -16; 0, 0, 0, 1]
  Y := !![42970335461875, 46218196936875, -13118820952125, -70102530264875; 0, 12694136933250, -6424836343625, -38857752824125; 0, 0, 11922837079625, -34288286979625; 0, 0, 0, 74942520014250]
  E₁ := !![218970, -812887, -5949671, -5058922; -1578409, -1593580, 4475391, 7156972; 0, 0, 748757, -2254705; 0, 0, 0, 0]
  E₂ := !![2599533, 1627118, -4922329, 7299289; -5346202, -3974143, 4202666, -2942686; 0, 0, 748757, -1548118; 0, 0, 0, 0]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 85 where
  U := !![24891875, -24822334, -22823890, 2180654; -4492004, 9937209, -5265056, 17242924; 0, 0, -17688752, 23831773; 0, 0, 22938125, 20460383]
  V := !![-19, 36, -13, -38; 41, 20, 20, 22; 0, 0, -28, -17; 0, 0, -20, -18]
  Y := !![9188591064750, -22940665782375, -274007221875, -27660131044000; 0, 16542744081000, -9341814638125, 54262031366000; 0, 0, 114563333591000, -45137726906250; 0, 0, 0, 126604008361500]
  E₁ := !![-17537192, 4701892, -2642179, -13449744; 5797337, 435671, 702392, 1981742; 0, 0, 219407, -1508978; 0, 0, -12370296, -8920412]
  E₂ := !![-7466562, 9757222, -4677448, -5976409; 10949727, -9634959, -10473140, 16012108; 0, 0, 1239258, -11942543; 0, 0, -695426, -9940263]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 85 where
  U := !![1, 0, -13473645, -23361359; 0, -26100312, 22030535, -5721611; 0, 0, 25253336, 5477906; 0, 0, -8949617, 11955625]
  V := !![1, 0, -26, 42; 0, 2, -8, 31; 0, 0, -25, 2; 0, 0, 26, 3]
  Y := !![0, 0, -614125, -614125; 0, 64115415199750, -144259686348875, 16028852878750; 0, 0, 170582228577875, -11933783243625; 0, 0, 0, 21136532960250]
  E₁ := !![0, 0, -3182991, -1141545; 0, -614125, -5773209, -9202511; 0, 0, -5751857, 787534; 0, 0, 6289255, 211384]
  E₂ := !![0, 0, -12305227, 3957051; 0, -614125, -5122397, 3710093; 0, 0, -7638031, -1329840; 0, 0, 7408681, 2097558]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 85
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 85) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 36) :
    coeffLin 85 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-1, 0, -2, -2, 0; 1, 0, 0, 1, 0; -1, -1, -1, 1, -1; 0, 1, 2, 0, 0; 0, 0, 0, 0, 1]

private theorem sturm : (Gamma0 85).index ≤ 6 * 18 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (18 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 85 2 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace85 : StrictTraceDelta 85 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![1, 4, -2, 3, 4], ![0, 0, 0, 0, 3], ![-2, -2, 1, -3, -2], ![-2, -2, 1, 0, -5], ![1, 1, 1, 0, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 85) (M := 85) (p := 2) (B := 36)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 6)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace85

end Paper60.SectionSeven.Brandt.Eight85
