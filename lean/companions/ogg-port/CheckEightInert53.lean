import CheckEightInertBase

/-! # The common inert prime 3 at level 53

The lattice data at level 53 come from the Brandt module at 53.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight53

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 53) := ⟨by decide⟩

private def g0 : CountedGram 53 27 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 14, 1; -1, -2, 1, 28]
    !![28, 1, 2, 1; 1, 14, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 53/4, 53/2] ![5, 3, 2, 1]
    [1, 2, 2, 4, 2, 0, 4, 4, 6, 10, 8, 4, 8, 8, 12, 4, 14, 8, 14, 16, 24, 12, 20, 8, 32, 14, 20, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 53 27 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, 0, -1; 1, 8, 3, -1; 0, 3, 8, -2; -1, -1, -2, 14]
    !![14, -2, 1, 1; -2, 8, -3, 0; 1, -3, 8, 1; 1, 0, 1, 4]
    !![1, 1/4, 0, -1/4; 0, 1, 12/31, -3/31; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![4, 31/4, 212/31, 53/4] ![3, 2, 2, 2]
    [1, 0, 2, 0, 4, 4, 6, 4, 6, 2, 8, 8, 16, 6, 12, 16, 12, 10, 18, 8, 16, 16, 16, 12, 26, 12, 20, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 53 27 :=
  checkedPrimeGram <| checkedGram
    !![6, 3, 3, 1; 3, 8, 3, 3; 3, 3, 10, -3; 1, 3, -3, 12]
    !![12, -3, -3, -1; -3, 10, -3, -3; -3, -3, 8, 3; -1, -3, 3, 6]
    !![1, 1/2, 1/2, 1/6; 0, 1, 3/13, 5/13; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 13/2, 106/13, 53/6] ![3, 3, 2, 2]
    [1, 0, 0, 2, 4, 4, 6, 4, 8, 6, 8, 4, 14, 6, 8, 12, 16, 6, 22, 6, 20, 16, 16, 14, 26, 16, 18, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 53 27 :=
  checkedPrimeGram <| checkedGram
    !![6, -3, 1, 1; -3, 6, 0, -1; 1, 0, 12, 6; 1, -1, 6, 12]
    !![12, 6, -1, 0; 6, 12, -1, 1; -1, -1, 6, -3; 0, 1, -3, 6]
    !![1, -1/2, 1/6, 1/6; 0, 1, 1/9, -1/9; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![6, 9/2, 106/9, 53/6] ![3, 3, 2, 2]
    [1, 0, 0, 6, 0, 0, 6, 0, 12, 18, 12, 0, 6, 6, 12, 0, 24, 6, 18, 6, 24, 12, 12, 6, 30, 24, 18, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 53 27 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 10, 3, -1; 1, 3, 12, 5; 0, -1, 5, 16]
    !![28, 1, -3, 1; 1, 6, -2, 1; -3, -2, 6, -2; 1, 1, -2, 4]
    !![1, 0, 1/2, 0; 0, 1, 3/10, -1/10; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 10, 53/5, 53/4] ![5, 2, 2, 2]
    [1, 2, 0, 0, 2, 2, 8, 0, 10, 14, 8, 4, 14, 4, 14, 8, 14, 4, 12, 6, 22, 26, 18, 18, 20, 10, 22, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 5 → CountedGram 53 27 := ![g0, g1, g2, g3, g4]

private noncomputable def family (i : Fin 4) : SH (Gamma0 53) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 4) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 4) (n : ℕ) (hn : n ≤ 27) :
    coeffLin 53 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 4) (Fin 4) ℤ :=
  !![6, 4, 0, 2; 0, 0, -2, 3; -2, -2, 0, -1; 0, 0, 0, -6]

private theorem sturm : (Gamma0 53).index ≤ 6 * 9 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 4, ∀ n : Fin (9 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 4, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 53 3 (family i) = ∑ j : Fin 4,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace53 : StrictTraceDelta 53 3 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
  let leftInverse : Fin 1 → Fin 4 → Fin 4 → ℤ :=
    ![![![-4, 4, -2, -2], ![1, -4, 2, 5], ![-3, 0, 0, -3], ![2, -2, -2, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 53) (M := 53) (p := 3) (B := 27)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 12)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace53

end Paper60.SectionSeven.Brandt.Eight53
