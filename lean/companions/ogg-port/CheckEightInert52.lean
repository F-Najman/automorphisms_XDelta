import CheckEightInertBase

/-! # The common inert prime 3 at level 52

The lattice data at level 26 come from the Brandt module at 2.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight52

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 26 21 :=
  checkedGram
    !![2, 1, -1, 1; 1, 2, -1, 1; -1, -1, 18, 8; 1, 1, 8, 18]
    !![18, -8, 1, -1; -8, 18, 1, -1; 1, 1, 2, -1; -1, -1, -1, 2]
    !![1, 1/2, -1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 3/2, 52/3, 13] ![5, 5, 1, 1]
    [1, 6, 0, 6, 6, 0, 0, 12, 0, 24, 18, 36, 6, 48, 18, 36, 6, 18, 36, 48, 0, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 26 21 :=
  checkedGram
    !![6, 3, 0, -1; 3, 6, 1, -1; 0, 1, 6, -3; -1, -1, -3, 6]
    !![6, -3, 1, 1; -3, 6, -1, 0; 1, -1, 6, 3; 1, 0, 3, 6]
    !![1, 1/2, 0, -1/6; 0, 1, 2/9, -1/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 9/2, 52/9, 13/3] ![3, 3, 3, 3]
    [1, 0, 0, 12, 0, 12, 12, 12, 0, 12, 12, 24, 12, 48, 12, 36, 0, 36, 12, 24, 12, 60]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 26 21 :=
  checkedGram
    !![4, 2, 2, -2; 2, 4, 2, -2; 2, 2, 10, 3; -2, -2, 3, 10]
    !![10, -3, -2, 2; -3, 10, -2, 2; -2, -2, 4, -2; 2, 2, -2, 4]
    !![1, 1/2, 1/2, -1/2; 0, 1, 1/3, -1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![4, 3, 26/3, 13/2] ![4, 4, 2, 2]
    [1, 0, 6, 0, 0, 18, 6, 18, 6, 36, 0, 0, 0, 42, 12, 54, 0, 36, 24, 36, 18, 54]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 3 → CountedLevelGram 26 21 := ![g0, g1, g2]

private def iso0 : IsoCert g0.G g1.G 26 where
  U := !![-18698, 85683, 90077, 57122; 142805, 95546, 74324, -114244; 0, 0, 140234, 50531; 0, 0, 85683, 9162]
  V := !![-10, 13, 0, 0; 13, -10, 10, 13; 0, 0, -4, 13; 0, 0, 13, 4]
  Y := !![695104436, 1328235896, 867797424, -1138696312; 0, 948357020, 1335670544, -918099936; 0, 0, 13482857180, 6545214520; 0, 0, 0, 1522749488]
  E₁ := !![50033, -42304, 47658, 96668; -7152, 34654, -31808, 67359; 0, 0, 3691, 77891; 0, 0, -8601, 44251]
  E₂ := !![78594, 14818, 2517, -79092; -64274, 6093, 113230, 96517; 0, 0, 21267, -3193; 0, 0, 83299, 26675]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 26 where
  U := !![-169331, -97463, -42300, -55783; 40341, -157551, 55163, -96124; 28561, 0, -117856, 182432; 228488, 85683, -86384, 188160]
  V := !![-2, -12, -9, -8; 12, 10, -8, -9; 0, 13, -9, -7; 13, 0, -11, 9]
  Y := !![20272694468, 13576106648, -24799788728, 47621662296; 0, 3611560420, -8799529856, 17695833168; 0, 0, 10635413360, -38179571456; 0, 0, 0, 34985590432]
  E₁ := !![-59849, 19517, 126846, 77918; -123881, -51634, 56086, -6001; 89019, -72110, -46273, 86092; 116050, -115693, -155160, -11574]
  E₂ := !![-85784, 53849, 45170, -72389; -150517, -135239, 67859, -183982; -51232, -101844, 91635, -161870; -17657, -19072, -1190, -39942]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 2) → IsoCert (grams 0).G (grams i.succ).G 26
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨k + 2, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 2) : SH (Gamma0 26) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 2) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 2) (n : ℕ) (hn : n ≤ 21) :
    coeffLin 26 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-3, 0; 2, 1]

private theorem sturm : (Gamma0 26).index ≤ 6 * 7 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 2, ∀ n : Fin (7 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 2, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 26 3 (family i) = ∑ j : Fin 2,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace52 : StrictTraceDelta 52 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
  let leftInverse : Fin 2 → Fin 2 → Fin 4 → ℤ :=
    ![![![-1, 0, 1, 0], ![-1, 0, -1, 0]], ![![1, -2, -1, -2], ![-2, 0, 0, 2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 52) (M := 26) (p := 3) (B := 21)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 12)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace52

theorem strictTrace130 : StrictTraceDelta 130 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 5]
  let degrees : Fin 4 → ℕ := ![1, 2, 5, 10]
  let leftInverse : Fin 2 → Fin 2 → Fin 4 → ℤ :=
    ![![![-1, -1, 0, 0], ![0, 1, 0, 0]], ![![-1, -1, -1, -1], ![-1, 2, 0, 1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 130) (M := 26) (p := 3) (B := 21)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 6)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace130

theorem strictTrace182 : StrictTraceDelta 182 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 7]
  let degrees : Fin 4 → ℕ := ![1, 2, 7, 14]
  let leftInverse : Fin 2 → Fin 2 → Fin 4 → ℤ :=
    ![![![-1, -1, 0, 0], ![0, 1, 0, 0]], ![![1, 1, -1, -1], ![-1, 0, 0, 1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 182) (M := 26) (p := 3) (B := 21)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 6)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace182

end Paper60.SectionSeven.Brandt.Eight52
