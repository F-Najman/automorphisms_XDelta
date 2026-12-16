import CheckEightInertBase

/-! # The common inert prime 2 at level 67

The lattice data at level 67 come from the Brandt module at 67.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight67

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 67) := ⟨by decide⟩

private def g0 : CountedGram 67 24 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 34, 0; 0, 1, 0, 34]
    !![34, 0, -1, 0; 0, 34, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 67/2, 67/2] ![4, 4, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 0, 0, 8, 0, 0, 4, 16, 20, 8, 24, 16, 0, 24, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 67 24 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 18, 1; 2, 1, 1, 18]
    !![18, 1, -1, -2; 1, 18, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 67/4, 67/4] ![3, 3, 1, 1]
    [1, 0, 4, 0, 4, 0, 0, 0, 4, 8, 16, 0, 8, 8, 8, 8, 12, 4, 12, 20, 16, 16, 8, 20, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 67 24 :=
  checkedPrimeGram <| checkedGram
    !![8, 0, -3, -2; 0, 8, 2, -3; -3, 2, 10, 0; -2, -3, 0, 10]
    !![10, 0, 3, 2; 0, 10, -2, 3; 3, -2, 8, 0; 2, 3, 0, 8]
    !![1, 0, -3/8, -1/4; 0, 1, 1/4, -3/8; 0, 0, 1, 0; 0, 0, 0, 1]
    ![8, 8, 67/8, 67/8] ![2, 2, 2, 2]
    [1, 0, 0, 0, 4, 4, 4, 4, 8, 4, 4, 4, 12, 4, 8, 8, 8, 8, 16, 8, 16, 12, 12, 4, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 67 24 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, -1, -2; 0, 6, 2, -1; -1, 2, 12, 0; -2, -1, 0, 12]
    !![12, 0, 1, 2; 0, 12, -2, 1; 1, -2, 6, 0; 2, 1, 0, 6]
    !![1, 0, -1/6, -1/3; 0, 1, 1/3, -1/6; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 67/6, 67/6] ![2, 2, 2, 2]
    [1, 0, 0, 4, 0, 0, 8, 4, 4, 4, 4, 8, 12, 4, 12, 12, 16, 4, 12, 0, 12, 8, 20, 4, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 67 24 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 0, -1; -1, 12, -2, 1; 0, -2, 12, -3; -1, 1, -3, 18]
    !![36, 3, 1, 2; 3, 6, 1, 0; 1, 1, 6, 1; 2, 0, 1, 4]
    !![1, -1/2, 0, -1/2; 0, 1, -4/23, 1/23; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![2, 23/2, 268/23, 67/4] ![5, 2, 2, 1]
    [1, 2, 0, 0, 2, 0, 6, 4, 4, 6, 8, 4, 12, 0, 10, 14, 16, 4, 16, 6, 16, 6, 12, 10, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g5 : CountedGram 67 24 :=
  checkedPrimeGram <| checkedGram
    !![6, -3, -1, -2; -3, 8, -2, 0; -1, -2, 8, -1; -2, 0, -1, 18]
    !![16, 7, 4, 2; 7, 12, 4, 1; 4, 4, 10, 1; 2, 1, 1, 4]
    !![1, -1/2, -1/6, -1/3; 0, 1, -5/13, -2/13; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![6, 13/2, 268/39, 67/4] ![3, 2, 2, 1]
    [1, 0, 0, 2, 6, 2, 4, 0, 2, 2, 10, 6, 8, 8, 14, 6, 14, 8, 18, 6, 6, 16, 10, 12, 26]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 6 → CountedGram 67 24 := ![g0, g1, g2, g3, g4, g5]

private noncomputable def family (i : Fin 5) : SH (Gamma0 67) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 5) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 5) (n : ℕ) (hn : n ≤ 24) :
    coeffLin 67 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 5) (Fin 5) ℤ :=
  !![-4, -2, -4, -2, -2; 4, 2, 2, 3, 5; 0, 2, 4, 4, 4; 0, 0, 0, -2, -2; 0, 0, 0, -2, -4]

private theorem sturm : (Gamma0 67).index ≤ 6 * 12 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 5, ∀ n : Fin (12 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 5, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 67 2 (family i) = ∑ j : Fin 5,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace67 : StrictTraceDelta 67 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 5 → ℕ := ![1, 2, 3, 4, 5]
  let leftInverse : Fin 1 → Fin 5 → Fin 5 → ℤ :=
    ![![![-4, 6, -2, 0, -2], ![-10, -3, -7, -4, 5], ![-2, 1, 5, -4, 1], ![8, -4, -4, 0, -4], ![4, -2, 6, 8, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 67) (M := 67) (p := 2) (B := 24)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 32)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace67

end Paper60.SectionSeven.Brandt.Eight67
