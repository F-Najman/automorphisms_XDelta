import CheckEightInertBase

/-! # The common inert prime 2 at level 169

The lattice data at level 169 come from the genus of the Pizer order at 13.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight169

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 169 124 :=
  checkedGram
    !![8, 1, 1, -1; 1, 18, -8, -5; 1, -8, 18, 8; -1, -5, 8, 18]
    !![22, -2, -3, 2; -2, 12, 5, 1; -3, 5, 14, -5; 2, 1, -5, 12]
    !![1, 1/8, 1/8, -1/8; 0, 1, -5/11, -3/11; 0, 0, 1, 5/12; 0, 0, 0, 1]
    ![8, 143/8, 156/11, 169/12] ![5, 4, 4, 4]
    [1, 0, 0, 0, 2, 0, 0, 0, 0, 6, 4, 0, 10, 2, 6, 0, 8, 6, 0, 0, 0, 0, 8, 10, 0, 6, 6, 14, 0, 14, 20, 0, 0, 0, 0, 10, 24, 0, 16, 8, 28, 0, 28, 8, 0, 0, 0, 0, 34, 16, 0, 18, 14, 8, 0, 18, 40, 0, 0, 0, 0, 22, 26, 0, 40, 12, 44, 0, 38, 28, 0, 0, 0, 0, 36, 38, 0, 30, 24, 28, 0, 28, 34, 0, 0, 0, 0, 34, 56, 0, 70, 16, 44, 0, 36, 36, 0, 0, 0, 0, 68, 20, 0, 36, 30, 52, 0, 30, 74, 0, 0, 0, 0, 32, 70, 0, 50, 26, 46, 0, 106, 46, 0, 0, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 169 124 :=
  checkedGram
    !![6, -2, -2, 1; -2, 18, 5, -9; -2, 5, 18, 4; 1, -9, 4, 24]
    !![30, 2, 3, -1; 2, 14, -5, 6; 3, -5, 12, -4; -1, 6, -4, 10]
    !![1, -1/3, -1/3, 1/6; 0, 1, 1/4, -1/2; 0, 0, 1, 2/5; 0, 0, 0, 1]
    ![6, 52/3, 65/4, 169/10] ![6, 4, 4, 3]
    [1, 0, 0, 2, 0, 0, 0, 0, 0, 4, 4, 0, 8, 2, 10, 0, 10, 8, 0, 0, 0, 0, 8, 6, 0, 12, 6, 8, 0, 4, 22, 0, 0, 0, 0, 18, 32, 0, 10, 8, 22, 0, 26, 12, 0, 0, 0, 0, 36, 18, 0, 20, 14, 16, 0, 20, 34, 0, 0, 0, 0, 10, 22, 0, 42, 12, 42, 0, 44, 26, 0, 0, 0, 0, 38, 34, 0, 30, 24, 30, 0, 34, 38, 0, 0, 0, 0, 34, 46, 0, 70, 16, 54, 0, 40, 28, 0, 0, 0, 0, 64, 26, 0, 20, 30, 56, 0, 36, 78, 0, 0, 0, 0, 30, 72, 0, 62, 26, 38, 0, 102, 36, 0, 0, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 169 124 :=
  checkedGram
    !![6, 3, 2, -2; 3, 8, 1, -1; 2, 1, 18, -5; -2, -1, -5, 44]
    !![36, -13, -3, 1; -13, 26, 0, 0; -3, 0, 10, 1; 1, 0, 1, 4]
    !![1, 1/2, 1/3, -1/3; 0, 1, 0, 0; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![6, 13/2, 52/3, 169/4] ![7, 6, 3, 2]
    [1, 0, 0, 2, 4, 0, 0, 0, 0, 2, 6, 0, 6, 2, 6, 0, 8, 2, 0, 0, 0, 0, 14, 6, 0, 10, 6, 12, 0, 8, 20, 0, 0, 0, 0, 12, 24, 0, 22, 8, 28, 0, 26, 14, 0, 0, 0, 0, 36, 16, 0, 24, 14, 22, 0, 22, 30, 0, 0, 0, 0, 20, 34, 0, 30, 12, 36, 0, 32, 30, 0, 0, 0, 0, 26, 30, 0, 20, 24, 12, 0, 42, 40, 0, 0, 0, 0, 40, 48, 0, 64, 16, 46, 0, 46, 38, 0, 0, 0, 0, 56, 40, 0, 34, 30, 54, 0, 26, 84, 0, 0, 0, 0, 28, 66, 0, 64, 26, 64, 0, 102, 34, 0, 0, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 169 124 :=
  checkedGram
    !![2, -1, 1, 1; -1, 20, -7, -7; 1, -7, 20, 7; 1, -7, 7, 46]
    !![88, 3, -3, -1; 3, 10, 3, 1; -3, 3, 10, -1; -1, 1, -1, 4]
    !![1, -1/2, 1/2, 1/2; 0, 1, -1/3, -1/3; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 39/2, 52/3, 169/4] ![11, 3, 3, 2]
    [1, 2, 0, 0, 2, 0, 0, 0, 0, 2, 8, 0, 8, 2, 4, 0, 10, 4, 0, 0, 0, 0, 12, 4, 0, 6, 6, 12, 0, 8, 20, 0, 0, 0, 0, 16, 22, 0, 24, 8, 24, 0, 32, 20, 0, 0, 0, 0, 36, 14, 0, 20, 14, 16, 0, 24, 32, 0, 0, 0, 0, 20, 28, 0, 30, 12, 44, 0, 24, 24, 0, 0, 0, 0, 28, 44, 0, 32, 24, 20, 0, 34, 28, 0, 0, 0, 0, 24, 60, 0, 60, 16, 48, 0, 44, 36, 0, 0, 0, 0, 58, 32, 0, 28, 30, 60, 0, 32, 88, 0, 0, 0, 0, 48, 64, 0, 68, 26, 64, 0, 100, 34, 0, 0, 0]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 4 → CountedLevelGram 169 124 := ![g0, g1, g2, g3]

private def iso0 : IsoCert g0.G g1.G 169 where
  U := !![180715, 163859, -150227, -71143; 0, -60078, -49841, 15005; 0, 0, -96600, 24009; 0, 0, 0, 95267]
  V := !![72, 28, 49, -18; 0, 57, 33, 69; 0, 0, -82, -46; 0, 0, 0, -69]
  Y := !![772968313, 1337498448, -1441717537, -668749224; 0, 769461901, -1209637442, -439483486; 0, 0, 1065657047, 120999775; 0, 0, 0, 718416803]
  E₁ := !![76991, 85207, 157284, 117590; 0, -20263, 12452, -17089; 0, 0, 46871, 16491; 0, 0, 0, -38896]
  E₂ := !![76991, 59856, -100268, -31009; 0, -20263, -35673, 48645; 0, 0, 46871, -37580; 0, 0, 0, -38896]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 169 where
  U := !![180715, 61427, 36807, 124488; 0, -134741, -60078, -31211; 0, -5108, 0, 131189; 0, 0, 0, -154912]
  V := !![72, -10, 13, -57; 0, 0, 40, 73; 0, 57, -72, 83; 0, 0, 0, -36]
  Y := !![772968313, 375937458, 250624972, 1337498448; 0, 974127830, 902391386, 977280525; 0, 0, 211195413, 525616871; 0, 0, 0, 1889710004]
  E₁ := !![76991, 1721, 12759, -42859; 0, -20263, -6296, -81059; 0, 0, -1209, -30152; 0, 0, 0, 32999]
  E₂ := !![76991, 33750, 19236, 117223; 0, -1209, 0, -35864; 0, -43269, -20263, -142499; 0, 0, 0, 32999]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 169 where
  U := !![185646, -181357, -158146, 38296; 0, -64275, 47030, 45858; 0, 29961, 104257, -135847; 0, 0, 0, -154912]
  V := !![-2, 23, 22, -82; 0, 19, 57, -15; 0, 57, -72, -68; 0, 0, 0, -36]
  Y := !![815726327, -1631454851, -1223594983, 407862065; 0, 1174265742, 1488682806, -2146315210; 0, 0, 914920877, -2064808707; 0, 0, 0, 3923433358]
  E₁ := !![-2197, -48463, 30375, -18505; 0, 8636, -41715, -22987; 0, 38532, -34312, -15671; 0, 0, 0, 32999]
  E₂ := !![-2197, -2701, 21844, 63268; 0, 2879, 40451, -26913; 0, -34443, -28555, 135674; 0, 0, 0, 32999]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 3) → IsoCert (grams 0).G (grams i.succ).G 169
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨k + 3, h⟩ => absurd h (by omega)

-- Three theta differences together with their T₂ images.
private def index : Fin 6 → Fin 3 := ![0, 1, 2, 0, 1, 2]
private def word : Fin 6 → List ℕ := ![[], [], [], [2], [2], [2]]

private noncomputable def family (i : Fin 6) : SH (Gamma0 169) :=
  heckeWord (word i) (thetaDiffL (grams (index i).succ) (grams 0) (isos (index i)))

private def q (i : Fin 6) : ℕ → ℤ :=
  heckeWordCoefficient (word i) (countDiffL (grams (index i).succ) (grams 0))

private theorem coeff_family (i : Fin 6) (n : ℕ) (hn : n ≤ 62) :
    coeffLin 169 n (family i) = (q i n : ℂ) := by
  have hw : ∀ j, (word j).prod ≤ 2 := by decide
  have hp : ∀ j, ∀ l ∈ word j, Nat.Prime l ∧ Nat.Coprime l 169 := by decide +kernel
  exact coeff_heckeWord (bound := 124) (word i) _ _
    (fun _ h ↦ coeffLin_thetaDiffL _ _ (isos (index i)) h) (hp i) n
    ((Nat.mul_le_mul hn (hw i)).trans (by decide))

private def A : Matrix (Fin 6) (Fin 6) ℤ :=
  !![0, 0, 0, 2, -2, -3; 0, 0, 0, -1, 2, 2; 0, 0, 0, -1, 1, 2; 1, 0, 0, 0, 0, 0; 0, 1, 0, 0, 0, 0; 0, 0, 1, 0, 0, 0]

private theorem sturm : (Gamma0 169).index ≤ 6 * 31 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 6, ∀ n : Fin (31 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 6, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 169 2 (family i) = ∑ j : Fin 6,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace169 : StrictTraceDelta 169 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 4, 5, 6]
  let leftInverse : Fin 1 → Fin 6 → Fin 6 → ℤ :=
    ![![![0, 0, 1, -1, 0, 0], ![0, 0, 1, 1, 0, 0], ![2, 0, 0, 0, 0, 0], ![0, -2, 0, 0, 2, 0], ![0, 4, 0, 0, -2, 4], ![0, -2, 0, 0, 2, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 169) (M := 169) (p := 2) (B := 62)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace169

end Paper60.SectionSeven.Brandt.Eight169
