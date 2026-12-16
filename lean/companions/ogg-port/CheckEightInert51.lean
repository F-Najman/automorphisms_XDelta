import CheckEightInertBase

/-! # The common inert prime 2 at level 51

The lattice data at level 51 come from the Brandt module at 17.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight51

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 51 24 :=
  checkedGram
    !![2, 1, -1, -1; 1, 12, -6, 1; -1, -6, 12, 2; -1, 1, 2, 14]
    !![28, -2, 1, 2; -2, 6, 3, -1; 1, 3, 6, -1; 2, -1, -1, 4]
    !![1, 1/2, -1/2, -1/2; 0, 1, -11/23, 3/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 204/23, 51/4] ![5, 2, 2, 1]
    [1, 2, 0, 0, 2, 0, 10, 8, 8, 6, 8, 4, 20, 4, 4, 20, 10, 2, 32, 4, 20, 12, 12, 12, 34]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 51 24 :=
  checkedGram
    !![4, -1, 1, 0; -1, 6, 2, -2; 1, 2, 10, -3; 0, -2, -3, 14]
    !![14, 3, -2, 0; 3, 10, -2, 1; -2, -2, 6, 1; 0, 1, 1, 4]
    !![1, -1/4, 1/4, 0; 0, 1, 9/23, -8/23; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![4, 23/4, 204/23, 51/4] ![3, 3, 2, 1]
    [1, 0, 2, 2, 2, 2, 8, 2, 6, 10, 8, 4, 20, 6, 10, 18, 10, 0, 28, 10, 12, 18, 14, 8, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 51 24 :=
  checkedGram
    !![4, 1, -1, -2; 1, 6, -3, 1; -1, -3, 6, 2; -2, 1, 2, 28]
    !![14, -2, 1, 1; -2, 12, 6, -1; 1, 6, 12, -1; 1, -1, -1, 2]
    !![1, 1/4, -1/4, -1/2; 0, 1, -11/23, 6/23; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 23/4, 102/23, 51/2] ![3, 3, 3, 1]
    [1, 0, 2, 6, 4, 4, 4, 0, 2, 12, 4, 4, 14, 8, 12, 8, 12, 0, 26, 12, 16, 36, 12, 4, 52]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 51 24 :=
  checkedGram
    !![6, -2, 2, 3; -2, 8, 1, -4; 2, 1, 8, -2; 3, -4, -2, 12]
    !![12, 2, -4, -3; 2, 8, -1, 2; -4, -1, 8, 2; -3, 2, 2, 6]
    !![1, -1/3, 1/3, 1/2; 0, 1, 5/22, -9/22; 0, 0, 1, -1/3; 0, 0, 0, 1]
    ![6, 22/3, 153/22, 17/2] ![3, 2, 2, 2]
    [1, 0, 0, 2, 4, 4, 10, 2, 4, 10, 4, 6, 18, 4, 10, 16, 16, 0, 26, 4, 20, 18, 14, 10, 38]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedLevelGram 51 24 :=
  checkedGram
    !![6, -3, 1, -2; -3, 6, -2, 1; 1, -2, 12, -6; -2, 1, -6, 12]
    !![12, 6, 1, 2; 6, 12, 2, 1; 1, 2, 6, 3; 2, 1, 3, 6]
    !![1, -1/2, 1/6, -1/3; 0, 1, -1/3, 0; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 9/2, 34/3, 17/2] ![3, 3, 2, 2]
    [1, 0, 0, 6, 0, 0, 6, 6, 12, 6, 12, 6, 18, 0, 6, 12, 12, 0, 30, 0, 12, 30, 18, 18, 42]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedLevelGram 51 24 :=
  checkedGram
    !![2, 1, 0, 0; 1, 6, -2, -1; 0, -2, 10, 5; 0, -1, 5, 28]
    !![28, -5, -1, 0; -5, 10, 2, 0; -1, 2, 6, -1; 0, 0, -1, 2]
    !![1, 1/2, 0, 0; 0, 1, -4/11, -2/11; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 11/2, 102/11, 51/2] ![5, 3, 2, 1]
    [1, 2, 0, 4, 2, 6, 8, 0, 4, 10, 4, 2, 14, 4, 8, 16, 18, 0, 28, 4, 16, 20, 12, 18, 44]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedLevelGram 51 24 := ![g0, g1, g2, g3, g4, g5]

private def iso0 : IsoCert g0.G g1.G 51 where
  U := !![1125700, 3257319, 1372012, 931921; 3340840, -2233270, -594274, 2000233; 0, 0, 1, -2984648; 0, 0, 0, 1]
  V := !![-20, 0, -4, 9; -17, 23, 13, 5; 0, 0, 1, -25; 0, 0, 0, 1]
  Y := !![1411671676698, -1447652066589, -329820926031, 2957645062440; 0, 652169090628, 389499019119, -1438639890300; 0, 0, 62471325195, -314975819970; 0, 0, 0, 2329181766720]
  E₁ := !![-1527224, 1468987, 768909, -136284; -565710, -1007161, -842944, 701143; 0, 0, 0, -58523; 0, 0, 0, 0]
  E₂ := !![-441451, -1277380, -538044, -131369; 1131420, -2092934, -725343, -169367; 0, 0, 0, -58523; 0, 0, 0, 0]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 51 where
  U := !![1125700, -2945032, -454764, 2161097; 3340840, -562850, 1645855, 1975026; 0, 0, -3294478, 697646; 0, 0, 1085773, -3380767]
  V := !![14, 14, 3, -14; -17, 23, 17, 0; 0, 0, -11, 17; 0, 0, -17, -14]
  Y := !![1411671676698, -777796618131, 2694974990931, 1396648155042; 0, 239835793671, -613148870421, -720482365863; 0, 0, 2259746529327, 329490890343; 0, 0, 0, 1988378399097]
  E₁ := !![1290693, -1019136, -1537739, -1053846; 1104710, 663259, -1004427, -910639; 0, 0, 478025, -1289670; 0, 0, 892736, 1289978]
  E₂ := !![1226109, -962948, -164882, 2104498; 1131420, 727843, -204323, 402881; 0, 0, 1072498, -1277395; 0, 0, 800104, 695505]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 51 where
  U := !![-211449, -2116370, -491361, 2920916; -245270, 2782269, -1955983, -1196846; 0, 0, -3094288, -2587873; 0, 0, -1393987, -1420292]
  V := !![21, 22, 0, -19; -5, 6, -11, -7; 0, 0, -5, 7; 0, 0, 19, -25]
  Y := !![8970921828, -144374562729, 26236775988, -48696447402; 0, 883075216932, -434804111055, -213657782076; 0, 0, 1334150034345, 2409925501863; 0, 0, 0, 1374673986288]
  E₁ := !![120420, -340198, 1592829, -1130006; -373765, 221523, -854218, 27716; 0, 0, -660748, 843859; 0, 0, -392463, 504890]
  E₂ := !![-192870, 328748, -526754, 1215572; -8125, 534813, 676784, 325941; 0, 0, 112030, 58771; 0, 0, -469447, -267888]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso3 : IsoCert g0.G g4.G 51 where
  U := !![-2382995, -2650467, -36672, -1771406; 1425150, 2377702, 2763522, -669072; 918731, 0, -2313308, 1367854; -334084, 0, 2330815, -401436]
  V := !![-11, 6, -22, 10; 12, -11, 0, -6; -17, 0, -16, 17; 0, 0, 19, -25]
  Y := !![250231121937, 617649851502, 337849627806, 124669919934; 0, 679289322276, 2161236978405, -589133202777; 0, 0, 2938724652357, -2045790415152; 0, 0, 0, 504640750374]
  E₁ := !![-97436, 291317, 379528, 700678; -669100, -345173, -1731020, 1248862; 572945, 108086, 839021, -1261476; -704881, -39304, -736676, 908214]
  E₂ := !![219822, 851399, 1787950, -365414; -828786, -1136477, -878896, -225264; 394741, 883489, 1514906, 27526; 506039, 0, -2004377, 706375]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso4 : IsoCert g0.G g5.G 51 where
  U := !![1, 1775967, -1188849, -1277643; 0, 3213268, -1137744, -1378133; 0, 0, -1845022, -302089; 0, 0, -1670420, 3133871]
  V := !![1, 24, -3, 9; 0, 4, 5, -19; 0, 0, 7, -4; 0, 0, -17, -14]
  Y := !![0, 132651, 0, -132651; 0, 1388456159886, -342878692518, -1046387964978; 0, 0, 819208270566, -1410121251810; 0, 0, 0, 1548862789824]
  E₁ := !![0, 139292, 436820, -217666; 0, 252021, 618243, -729554; 0, 0, -152542, 227634; 0, 0, -1273897, -729265]
  E₂ := !![0, 1546949, -744969, -102779; 0, 252021, 352194, -1305226; 0, 0, -122225, -287257; 0, 0, 1073554, -759582]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 5) → IsoCert (grams 0).G (grams i.succ).G 51
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨3, _⟩ => iso3
  | ⟨4, _⟩ => iso4
  | ⟨k + 5, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 5) : SH (Gamma0 51) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 5) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 24) :
    coeffLin 51 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-4, 0, 0, -4, 2; 0, -2, -2, -2, -2; 2, 0, 0, 6, -1; 0, 0, 2, 0, 1; 0, 0, 0, 0, 0]

private theorem sturm : (Gamma0 51).index ≤ 6 * 12 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (12 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 51 2 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace51 : StrictTraceDelta 51 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![-8, 12, -6, -10, 4], ![8, 6, 6, 10, -4], ![-13, -12, -3, 4, 2], ![-5, -6, 3, -4, -2], ![6, 0, 0, -6, 6]]]
  exact fixedTrace_of_degeneracy_scaled (N := 51) (M := 51) (p := 2) (B := 24)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 36)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace51

end Paper60.SectionSeven.Brandt.Eight51
