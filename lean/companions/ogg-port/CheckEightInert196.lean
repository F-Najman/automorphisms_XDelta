import CheckEightInertBase

/-! # The common inert prime 3 at level 196

The lattice data at level 98 come from the Brandt module at 2.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight196

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 98 84 :=
  checkedGram
    !![2, 1, -1, 1; 1, 2, -1, 0; -1, -1, 66, -33; 1, 0, -33, 66]
    !![66, -33, 0, -1; -33, 66, 1, 1; 0, 1, 2, 1; -1, 1, 1, 2]
    !![1, 1/2, -1/2, 1/2; 0, 1, -1/3, -1/3; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![2, 3/2, 196/3, 49] ![10, 10, 1, 1]
    [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 0, 0, 6, 0, 0, 12, 0, 12, 0, 0, 0, 6, 0, 6, 12, 0, 0, 12, 0, 18, 18, 36, 6, 48, 18, 48, 0, 18, 36, 48, 0, 36, 0, 36, 6, 72, 36, 0, 12, 36, 18, 36, 0, 48, 36, 36, 0, 12, 0, 84, 6, 36, 18, 48, 0, 36, 36, 0, 0, 30, 36, 42, 12, 72, 0, 48, 0, 6, 36, 36, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 98 84 :=
  checkedGram
    !![6, 3, 0, 1; 3, 6, -1, 1; 0, -1, 22, -11; 1, 1, -11, 22]
    !![22, -11, -1, -1; -11, 22, 1, 0; -1, 1, 6, 3; -1, 0, 3, 6]
    !![1, 1/2, 0, 1/6; 0, 1, -2/9, 1/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 9/2, 196/9, 49/3] ![6, 6, 3, 3]
    [1, 0, 0, 6, 0, 0, 0, 0, 0, 6, 0, 6, 6, 12, 12, 12, 0, 0, 6, 12, 0, 36, 6, 12, 0, 12, 0, 6, 0, 12, 12, 12, 0, 18, 18, 36, 6, 12, 18, 24, 0, 18, 12, 18, 6, 36, 12, 36, 6, 60, 12, 30, 12, 24, 18, 36, 12, 30, 12, 36, 12, 12, 0, 72, 0, 36, 18, 24, 0, 36, 36, 36, 6, 30, 12, 42, 12, 72, 24, 36, 0, 54, 36, 36, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 98 84 :=
  checkedGram
    !![10, -5, -2, -3; -5, 10, 3, 1; -2, 3, 14, 7; -3, 1, 7, 14]
    !![14, 7, -1, 3; 7, 14, -3, 2; -1, -3, 10, -5; 3, 2, -5, 10]
    !![1, -1/2, -1/5, -3/10; 0, 1, 4/15, -1/15; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![10, 15/2, 196/15, 49/5] ![4, 4, 4, 4]
    [1, 0, 0, 0, 0, 6, 0, 6, 0, 6, 6, 6, 0, 6, 6, 12, 0, 6, 6, 0, 6, 24, 6, 12, 0, 12, 6, 24, 6, 12, 12, 24, 0, 24, 6, 36, 6, 12, 0, 24, 6, 6, 24, 18, 6, 30, 12, 24, 0, 66, 12, 30, 6, 24, 24, 24, 6, 30, 12, 24, 12, 30, 24, 78, 0, 36, 24, 24, 6, 48, 36, 36, 6, 30, 12, 48, 0, 72, 24, 36, 6, 54, 6, 48, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 98 84 :=
  checkedGram
    !![12, -6, 6, -4; -6, 12, -2, 6; 6, -2, 14, -7; -4, 6, -7, 14]
    !![14, 7, -6, -2; 7, 14, -4, -6; -6, -4, 12, 6; -2, -6, 6, 12]
    !![1, -1/2, 1/2, -1/3; 0, 1, 1/9, 4/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![12, 9, 98/9, 49/6] ![4, 4, 4, 4]
    [1, 0, 0, 0, 0, 0, 6, 12, 0, 6, 0, 6, 0, 0, 0, 12, 0, 18, 6, 18, 0, 12, 6, 12, 6, 12, 12, 18, 12, 12, 12, 0, 0, 18, 0, 36, 6, 12, 12, 24, 0, 36, 36, 18, 6, 36, 12, 0, 0, 72, 12, 30, 0, 24, 6, 36, 0, 30, 12, 18, 12, 36, 12, 84, 0, 36, 18, 24, 18, 36, 36, 36, 6, 36, 12, 72, 18, 72, 24, 36, 0, 54, 18, 18, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 98 84 :=
  checkedGram
    !![4, 2, 2, 2; 2, 4, 0, 2; 2, 0, 34, 17; 2, 2, 17, 34]
    !![34, -17, -2, 0; -17, 34, 2, -2; -2, 2, 4, -2; 0, -2, -2, 4]
    !![1, 1/2, 1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 3, 98/3, 49/2] ![7, 7, 2, 2]
    [1, 0, 6, 0, 0, 0, 6, 0, 6, 0, 0, 0, 0, 0, 12, 0, 0, 18, 6, 18, 0, 36, 0, 0, 6, 36, 12, 18, 0, 36, 0, 0, 6, 18, 0, 36, 0, 36, 12, 0, 0, 36, 12, 0, 0, 36, 0, 0, 0, 60, 6, 72, 0, 0, 6, 36, 12, 72, 0, 18, 0, 36, 12, 72, 0, 36, 18, 72, 18, 36, 36, 0, 6, 36, 48, 72, 18, 72, 48, 0, 0, 72, 18, 18, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 98 84 :=
  checkedGram
    !![2, 0, 0, -1; 0, 10, -2, -1; 0, -2, 20, 10; -1, -1, 10, 30]
    !![50, 0, -1, 2; 0, 10, 1, 0; -1, 1, 6, -2; 2, 0, -2, 4]
    !![1, 0, 0, -1/2; 0, 1, -1/5, -1/10; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 10, 98/5, 49/2] ![9, 4, 3, 2]
    [1, 2, 0, 0, 2, 2, 4, 0, 0, 6, 2, 4, 0, 2, 12, 8, 2, 14, 4, 12, 2, 36, 4, 8, 4, 10, 10, 20, 0, 8, 8, 8, 0, 20, 2, 36, 6, 24, 8, 32, 2, 26, 12, 28, 4, 34, 8, 8, 0, 60, 20, 20, 2, 28, 12, 32, 12, 36, 20, 20, 8, 34, 16, 72, 2, 36, 20, 32, 14, 40, 36, 24, 4, 34, 20, 64, 12, 72, 16, 40, 2, 38, 14, 28, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 98 84 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 98 where
  U := !![50422, -67229, -50992, -79462; 16805, -50422, 107130, -36930; 0, 0, -32814, -114105; 0, 0, -133199, 104158]
  V := !![-16, -33, -16, -16; -17, 16, -16, 32; 0, 0, 48, -1; 0, 0, 47, -48]
  Y := !![37470692, -123943736, -15377376, 4804744; 0, 106652420, -35551264, 4804744; 0, 0, 5041127252, -10774423016; 0, 0, 0, 11927857928]
  E₁ := !![3430, -27955, -60341, 9256; 6003, -13891, 40249, -2213; 0, 0, -70796, 56223; 0, 0, -15287, -49657]
  E₂ := !![-13891, 27955, -645, 27033; -6003, 3430, -11800, 60395; 0, 0, -14713, -56951; 0, 0, 49503, -105740]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 98 where
  U := !![37564, 87985, 23667, 124987; 8907, -96892, -40162, 20996; 0, 0, -60607, -54672; 0, 0, 19416, -107941]
  V := !![6, 43, 18, 0; -37, 6, -43, 37; 0, 0, 19, -38; 0, 0, -38, 19]
  Y := !![18622156, 20695248, 33781384, 103591488; 0, 87799768, 74378864, -23691696; 0, 0, 1767053680, -948581592; 0, 0, 0, 3077160016]
  E₁ := !![-30919, 21869, -75582, 48274; 37127, -2024, 28222, -16938; 0, 0, 9449, 12901; 0, 0, 45619, -28456]
  E₂ := !![6208, -37127, -27305, 6823; -13637, -39151, 22529, -62668; 0, 0, -19279, 31255; 0, 0, 27265, 272]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 98 where
  U := !![-113082, -62661, -45222, 40853; -59555, 105409, -108135, -53454; 100842, 84035, -76128, -28848; 117649, -100842, 34336, -6192]
  V := !![18, -18, 36, -41; 36, 18, 41, 44; 0, 49, 39, -29; 49, 0, 29, 10]
  Y := !![4367412140, -2109614640, -281797824, -1070796608; 0, 8769715612, -10162061000, -2120305264; 0, 0, 3283844956, 1532749008; 0, 0, 0, 250606776]
  E₁ := !![-23362, -13350, -73663, 36727; 1056, -23768, -36629, 98787; 34968, -41151, 33369, 15125; -18531, -22963, 12861, -105289]
  E₂ := !![-22008, 42189, -30775, 9315; 42532, -13776, -52907, -9660; -24461, 115988, -94524, -36375; -14695, -16753, -41635, 11258]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 98 where
  U := !![105409, 0, -22927, -5488; 117649, -29047, -128336, 64881; 117649, 0, -128336, -98784; 0, 16807, 0, -47280]
  V := !![-44, 0, 5, 0; 0, -44, 44, -5; 49, 0, 39, 0; 0, 49, 49, -39]
  Y := !![4774219744, -713870808, -10217766944, -5644026584; 0, 103728688, 767219656, -43149400; 0, 0, 5551427560, 6255735528; 0, 0, 0, 2568109600]
  E₁ := !![-58790, -2744, -6490, 2184; -116990, 45482, -25671, -24338; -116990, -49392, -94462, 39312; 0, -31186, -16094, 17958]
  E₂ := !![-41324, 0, 3746, -2576; 0, 12184, 0, -71070; 99524, 0, -62536, -42056; 117649, -21212, -128336, 1864]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 98 where
  U := !![16808, 20757, 60822, -55881; 50421, -41514, 113613, 7270; 0, -16807, -16848, 66720; 0, -33614, -84035, -47280]
  V := !![-48, 25, 24, -19; 0, 40, 41, -16; 0, 0, -6, 47; 49, 0, 49, 10]
  Y := !![37472064, -26273800, 185694712, -93070992; 0, 287867552, 1342282480, 813071896; 0, 0, 2214615172, 3317221600; 0, 0, 0, 3402280112]
  E₁ := !![-36173, 12760, -18864, 16820; -21061, -4082, -8341, 52232; 33360, -6860, 27360, 1472; -23640, -13720, -32558, -39639]
  E₂ := !![4630, -18356, 11359, 54731; 20580, -18488, 53044, 38600; 0, -15092, -39271, -26760; 8404, -1455, 13412, 595]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 98
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 98) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 84) :
    coeffLin 98 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-9, -6, -6, -9, -5; 6, 6, 6, 0, 6; 3, 3, 0, 9, 4; 0, 0, 3, 3, 2; 0, 0, 0, 0, -6]

private theorem sturm : (Gamma0 98).index ≤ 6 * 28 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (28 + 1),
    ((3 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 98 3 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((3 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace196 : StrictTraceDelta 196 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 10 → ℕ := ![1, 2, 3, 4, 5, 6, 7, 9, 10, 14]
  let leftInverse : Fin 2 → Fin 5 → Fin 10 → ℤ :=
    ![![![-5, 0, 5, 0, -1, 0, -1, 2, 0, 0], ![-2, 0, 2, 0, 8, 0, 1, -2, 0, 0], ![-4, 0, -3, 0, -5, 0, 2, 3, 0, 0], ![0, 0, 0, 0, 0, 0, 0, -7, 0, 0], ![6, 0, -6, 0, -3, 0, -3, 6, 0, 0]], ![![2, -5, 5, -2, 6, 5, -1, -5, -1, -1], ![-2, -2, 2, 2, -6, 2, 1, -2, 8, 1], ![3, -4, -3, -3, 2, -3, 2, -4, -5, 2], ![-7, 0, 0, 7, 0, 0, 0, 0, 0, 0], ![6, 6, -6, -6, -3, -6, -3, 6, -3, -3]]]
  exact fixedTrace_of_degeneracy_scaled (N := 196) (M := 98) (p := 3) (B := 84)
    (by decide) (by decide) family q coeff_family A (d := 3) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 42)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace196

end Paper60.SectionSeven.Brandt.Eight196
