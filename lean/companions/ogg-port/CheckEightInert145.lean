import CheckEightInertBase

/-! # The common inert prime 2 at level 145

The lattice data at level 29 come from the Brandt module at 29.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight145

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 29) := ⟨by decide⟩

private def g0 : CountedGram 29 10 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 8, 1; -1, -2, 1, 16]
    !![16, 1, 2, 1; 1, 8, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 29/4, 29/2] ![3, 2, 1, 1]
    [1, 2, 2, 4, 6, 4, 8, 8, 10, 10, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 29 10 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, -1, 0; 1, 4, 0, 1; -1, 0, 8, 2; 0, 1, 2, 8]
    !![8, -2, 1, 0; -2, 8, 0, -1; 1, 0, 4, -1; 0, -1, -1, 4]
    !![1, 1/4, -1/4, 0; 0, 1, 1/15, 4/15; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![4, 15/4, 116/15, 29/4] ![2, 2, 1, 1]
    [1, 0, 4, 2, 4, 6, 14, 8, 16, 10, 14]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 29 10 :=
  checkedPrimeGram <| checkedGram
    !![6, -3, 2, -2; -3, 6, 1, 3; 2, 1, 8, -3; -2, 3, -3, 8]
    !![8, 5, -3, -1; 5, 10, -4, -4; -3, -4, 6, 3; -1, -4, 3, 6]
    !![1, -1/2, 1/3, -1/3; 0, 1, 4/9, 4/9; 0, 0, 1, -1/2; 0, 0, 0, 1]
    ![6, 9/2, 58/9, 29/6] ![2, 2, 2, 2]
    [1, 0, 0, 6, 12, 6, 6, 0, 12, 18, 18]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 3 → CountedGram 29 10 := ![g0, g1, g2]

private noncomputable def family (i : Fin 2) : SH (Gamma0 29) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 2) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 2) (n : ℕ) (hn : n ≤ 10) :
    coeffLin 29 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 2) (Fin 2) ℤ :=
  !![-2, 1; 1, 0]

private theorem sturm : (Gamma0 29).index ≤ 6 * 5 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 2, ∀ n : Fin (5 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 2 (q i) n = ∑ j : Fin 2, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 29 2 (family i) = ∑ j : Fin 2,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace145 : StrictTraceDelta 145 2 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 5]
  let degrees : Fin 4 → ℕ := ![1, 2, 5, 10]
  let leftInverse : Fin 2 → Fin 2 → Fin 4 → ℤ :=
    ![![![-1, 1, 0, 0], ![-1, -1, 0, 0]], ![![-1, 1, -1, 1], ![-1, -1, -1, -1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 145) (M := 29) (p := 2) (B := 10)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace145

end Paper60.SectionSeven.Brandt.Eight145
