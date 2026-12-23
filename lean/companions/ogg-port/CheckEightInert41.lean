import CheckEightInertBase

/-! # The common inert prime 2 at level 41

The lattice data at level 41 come from the Brandt module at 41.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight41

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 41) := ⟨by decide⟩

private def g0 : CountedGram 41 14 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 1, 1; 1, 2, 0, 1; 1, 0, 28, 14; 1, 1, 14, 28]
    !![28, -14, -1, 0; -14, 28, 1, -1; -1, 1, 2, -1; 0, -1, -1, 2]
    !![1, 1/2, 1/2, 1/2; 0, 1, -1/3, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 3/2, 82/3, 41/2] ![4, 4, 1, 1]
    [1, 6, 0, 6, 6, 0, 0, 12, 0, 6, 0, 0, 6, 12, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 41 14 :=
  checkedPrimeGram <| checkedGram
    !![4, 2, 0, -1; 2, 4, 1, -1; 0, 1, 14, -7; -1, -1, -7, 14]
    !![14, -7, 1, 1; -7, 14, -1, 0; 1, -1, 4, 2; 1, 0, 2, 4]
    !![1, 1/2, 0, -1/4; 0, 1, 1/3, -1/6; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![4, 3, 41/3, 41/4] ![3, 3, 1, 1]
    [1, 0, 6, 0, 0, 0, 6, 6, 18, 12, 12, 6, 12, 12, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 41 14 :=
  checkedPrimeGram <| checkedGram
    !![8, 4, 3, 2; 4, 8, 1, 3; 3, 1, 8, 4; 2, 3, 4, 8]
    !![8, -4, -3, 1; -4, 8, 2, -3; -3, 2, 8, -4; 1, -3, -4, 8]
    !![1, 1/2, 3/8, 1/4; 0, 1, -1/12, 1/3; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![8, 6, 41/6, 41/8] ![2, 2, 2, 2]
    [1, 0, 0, 0, 12, 6, 6, 6, 0, 6, 6, 18, 24, 0, 12]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 41 14 :=
  checkedPrimeGram <| checkedGram
    !![6, 3, 0, 2; 3, 6, -2, 2; 0, -2, 10, -5; 2, 2, -5, 10]
    !![10, -5, -2, -2; -5, 10, 2, 0; -2, 2, 6, 3; -2, 0, 3, 6]
    !![1, 1/2, 0, 1/3; 0, 1, -4/9, 2/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 9/2, 82/9, 41/6] ![2, 2, 2, 2]
    [1, 0, 0, 6, 0, 6, 12, 0, 12, 6, 18, 0, 18, 12, 6]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 4 → CountedGram 41 14 := ![g0, g1, g2, g3]

private noncomputable def family (i : Fin 3) : SH (Gamma0 41) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 3) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 3) (n : ℕ) (hn : n ≤ 14) :
    coeffLin 41 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 3) (Fin 3) ℤ :=
  !![-3, -1, -3; 2, 0, 1; 0, 1, 2]

private theorem sturm : (Gamma0 41).index ≤ 6 * 7 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 3, ∀ n : Fin (7 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 3, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 41 2 (family i) = ∑ j : Fin 3,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace41 : StrictTraceDelta 41 2 := by
  intro _ _
  let ds : Fin 1 → ℕ := ![1]
  let degrees : Fin 3 → ℕ := ![1, 2, 3]
  let leftInverse : Fin 1 → Fin 3 → Fin 3 → ℤ :=
    ![![![0, 1, 0], ![0, -1, -1], ![-1, 0, 1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 41) (M := 41) (p := 2) (B := 14)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 6)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace41

end Paper60.SectionSeven.Brandt.Eight41
