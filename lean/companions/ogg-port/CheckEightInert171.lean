import CheckEightInertBase

/-! # The common inert prime 2 at level 171

The lattice data at level 57 come from the Brandt module at 3.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight171

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 57 28 :=
  checkedGram
    !![2, 0, 1, 0; 0, 6, 0, -3; 1, 0, 10, 0; 0, -3, 0, 30]
    !![30, 0, -3, 0; 0, 10, 0, 1; -3, 0, 6, 0; 0, 1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 6, 19/2, 57/2] ![5, 3, 2, 1]
    [1, 2, 0, 2, 6, 4, 0, 8, 8, 2, 8, 4, 6, 4, 8, 4, 14, 12, 0, 22, 28, 8, 28, 20, 8, 14, 40, 2, 40]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 57 28 :=
  checkedGram
    !![4, 2, 1, -2; 2, 4, 2, -1; 1, 2, 20, 9; -2, -1, 9, 20]
    !![20, -9, -1, 2; -9, 20, -2, 1; -1, -2, 4, -2; 2, 1, -2, 4]
    !![1, 1/2, 1/4, -1/2; 0, 1, 1/2, 0; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 3, 19, 57/4] ![4, 4, 1, 1]
    [1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 12, 12, 0, 24, 24, 0, 24, 0, 6, 24, 24, 0, 12, 12, 6, 24, 12, 0, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 57 28 :=
  checkedGram
    !![4, -1, 1, 2; -1, 8, -2, 1; 1, -2, 8, 2; 2, 1, 2, 16]
    !![16, 2, -1, -2; 2, 8, 2, -1; -1, 2, 8, -1; -2, -1, -1, 4]
    !![1, -1/4, 1/4, 1/2; 0, 1, -7/31, 6/31; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![4, 31/4, 228/31, 57/4] ![3, 2, 2, 1]
    [1, 0, 2, 0, 4, 4, 2, 4, 10, 0, 12, 8, 4, 8, 16, 4, 20, 12, 2, 24, 24, 4, 20, 12, 10, 20, 20, 0, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 57 28 :=
  checkedGram
    !![2, -1, 1, -1; -1, 8, -2, -1; 1, -2, 16, -4; -1, -1, -4, 16]
    !![32, 4, -1, 2; 4, 8, 1, 1; -1, 1, 4, 1; 2, 1, 1, 4]
    !![1, -1/2, 1/2, -1/2; 0, 1, -1/5, -1/5; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![2, 15/2, 76/5, 57/4] ![5, 2, 1, 1]
    [1, 2, 0, 0, 6, 0, 4, 0, 8, 2, 16, 8, 2, 12, 24, 6, 14, 8, 0, 22, 20, 10, 20, 12, 8, 22, 24, 0, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 4 → CountedLevelGram 57 28 := ![g0, g1, g2, g3]

private def iso0 : IsoCert g0.G g1.G 57 where
  U := !![2736741, 441306, -1473520, -3167693; 4788315, 1156108, 1719711, 3012266; 521284, -130321, 260642, -832269; 0, 2476099, -4232736, -3783105]
  V := !![-4, 26, 13, -13; 27, 0, 21, 13; -19, -19, -15, -26; 0, -19, -27, 19]
  Y := !![1386998899254, -13063884606, 1814889733263, 2022463122120; 0, 1537017451992, -5296813330905, -4755191401350; 0, 0, 5290827152373, 10119344425722; 0, 0, 0, 5126678188542]
  E₁ := !![508161, 2795409, 2675010, -907286; -361629, 606818, -361412, -608739; -185193, 428321, 396519, -544924; 2583801, 2671947, 3818122, 1234411]
  E₂ := !![2110981, -98068, 1912640, 2269308; 1488403, 725751, -1567318, -2669925; -2645532, -1627625, 1780068, 1996454; -1843029, 501728, -2107611, -1870891]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 57 where
  U := !![2736741, -1704649, 3979258, 3623787; 4788315, -3836079, 4074571, -1507292; 521284, -781926, -3127704, -4090294; 0, 0, 2301478, 3925991]
  V := !![21, 26, -14, 19; 8, -19, 6, 26; 0, -19, 21, -7; 0, -19, -27, 19]
  Y := !![1386998899254, -2221843572657, 1456002737019, -1938479763357; 0, 902496231882, -950636781846, 1818267838776; 0, 0, 2691701918361, 5715730638099; 0, 0, 0, 5925117807198]
  E₁ := !![769024, -717794, -1102107, 853936; 1225719, 2607077, 635263, -1156502; 82308, 2904420, 574853, -1162234; 0, -2075823, -1011767, 1026026]
  E₂ := !![3064382, -2185767, 4859986, 2960840; -1157129, 957136, -79133, 2371278; -1404053, 990615, -2793140, -1486659; -1843029, 1649079, 890513, 3748602]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 57 where
  U := !![1, 2541259, 1889655, -2059965; 0, -226124, -2335311, -4663363; 0, -5082519, -3779309, 4119929; 0, 912247, -2467422, 174450]
  V := !![1, -21, 6, -4; 0, 15, -21, -5; 0, -19, -2, 22; 0, -19, -27, 19]
  Y := !![0, 0, 0, 0; 0, 2385213244344, 2155064458401, -3069199514754; 0, 0, 2776177149732, -2259433492218; 0, 0, 0, 2609886799242]
  E₁ := !![0, 725522, -26784, -180232; 0, 2273385, 2374211, -2435967; 0, -1451045, 53569, 360464; 0, 1004389, -332149, -974210]
  E₂ := !![0, -471127, 668860, 2103376; 0, 1732979, 994262, -2760372; 0, 605804, -41294, 1477227; 0, 2786966, 1746162, -338941]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 3) → IsoCert (grams 0).G (grams i.succ).G 57
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨k + 3, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 3) : SH (Gamma0 57) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 3) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 3) (n : ℕ) (hn : n ≤ 28) :
    coeffLin 57 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-1, -1, 0; -2, 0, 0; 0, 0, -2]

private theorem sturm : (Gamma0 57).index ≤ 6 * 14 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 3, ∀ n : Fin (14 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 3, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 57 2 (family i) = ∑ j : Fin 3,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace171 : StrictTraceDelta 171 2 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 3]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 5, 6, 9]
  let leftInverse : Fin 2 → Fin 3 → Fin 6 → ℤ :=
    ![![![2, 2, 0, 0, 0, 0], ![-6, -2, 0, 0, 0, 0], ![-2, -2, 0, -2, 0, 0]], ![![-1, -1, 2, 1, 2, 0], ![7, 3, -6, 1, -2, 0], ![-2, -2, 4, -2, 0, -4]]]
  exact fixedTrace_of_degeneracy_scaled (N := 171) (M := 57) (p := 2) (B := 28)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 8)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace171

end Paper60.SectionSeven.Brandt.Eight171
