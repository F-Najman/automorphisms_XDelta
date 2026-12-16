import CheckEightInertBase

/-! # The common inert prime 3 at level 172

The lattice data at level 43 come from the Brandt module at 43.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight172

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 43) := ⟨by decide⟩

private def g0 : CountedGram 43 24 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, 1, 0; 0, 2, 0, 1; 1, 0, 22, 0; 0, 1, 0, 22]
    !![22, 0, -1, 0; 0, 22, 0, -1; -1, 0, 2, 0; 0, -1, 0, 2]
    !![1, 0, 1/2, 0; 0, 1, 0, 1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 2, 43/2, 43/2] ![4, 4, 1, 1]
    [1, 4, 4, 0, 4, 8, 0, 0, 4, 4, 8, 8, 16, 16, 16, 16, 4, 32, 20, 0, 24, 16, 32, 8, 48]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 43 24 :=
  checkedPrimeGram <| checkedGram
    !![4, 0, 1, 2; 0, 4, 2, 1; 1, 2, 12, 1; 2, 1, 1, 12]
    !![12, 1, -1, -2; 1, 12, -2, -1; -1, -2, 4, 0; -2, -1, 0, 4]
    !![1, 0, 1/4, 1/2; 0, 1, 1/2, 1/4; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 4, 43/4, 43/4] ![3, 3, 2, 2]
    [1, 0, 4, 0, 4, 0, 8, 8, 4, 8, 16, 12, 16, 12, 8, 8, 20, 12, 20, 8, 24, 24, 16, 4, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 43 24 :=
  checkedPrimeGram <| checkedGram
    !![6, 0, 2, -1; 0, 6, 1, 2; 2, 1, 8, 0; -1, 2, 0, 8]
    !![8, 0, -2, 1; 0, 8, -1, -2; -2, -1, 6, 0; 1, -2, 0, 6]
    !![1, 0, 1/3, -1/6; 0, 1, 1/6, 1/3; 0, 0, 1, 0; 0, 0, 0, 1]
    ![6, 6, 43/6, 43/6] ![2, 2, 2, 2]
    [1, 0, 0, 4, 4, 4, 8, 4, 12, 8, 8, 4, 16, 4, 16, 16, 20, 4, 24, 16, 24, 16, 20, 20, 32]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 43 24 :=
  checkedPrimeGram <| checkedGram
    !![2, 1, 0, -1; 1, 8, -2, 0; 0, -2, 12, -3; -1, 0, -3, 12]
    !![24, -3, 0, 2; -3, 6, 1, 0; 0, 1, 4, 1; 2, 0, 1, 4]
    !![1, 1/2, 0, -1/2; 0, 1, -4/15, 1/15; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![2, 15/2, 172/15, 43/4] ![5, 2, 2, 2]
    [1, 2, 0, 0, 6, 0, 10, 4, 8, 8, 18, 10, 12, 4, 14, 22, 12, 10, 20, 8, 16, 18, 16, 12, 36]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 4 → CountedGram 43 24 := ![g0, g1, g2, g3]

private noncomputable def family (i : Fin 3) : SH (Gamma0 43) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 3) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 3) (n : ℕ) (hn : n ≤ 24) :
    coeffLin 43 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 3) (Fin 3) ℤ :=
  !![4, 2, 3; -4, -4, -1; 0, 0, -4]

private theorem sturm : (Gamma0 43).index ≤ 6 * 8 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 3, ∀ n : Fin (8 + 1),
    ((2 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 3, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 43 3 (family i) = ∑ j : Fin 3,
      ((A j i : ℂ) / ((2 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace172 : StrictTraceDelta 172 3 := by
  intro _ _
  let ds : Fin 3 → ℕ := ![1, 2, 4]
  let degrees : Fin 9 → ℕ := ![1, 2, 3, 4, 5, 6, 8, 10, 12]
  let leftInverse : Fin 3 → Fin 3 → Fin 9 → ℤ :=
    ![![![-4, 0, -3, 0, 1, 0, 0, 0, 0], ![0, 0, 2, 0, 0, 0, 0, 0, 0], ![4, 0, 2, 0, -2, 0, 0, 0, 0]], ![![-6, -4, -3, 0, 1, -3, 0, 1, 0], ![-2, 0, -3, 0, 3, 2, 0, 0, 0], ![8, 4, 4, 0, -4, 2, 0, -2, 0]], ![![-8, -4, -6, -2, 2, -3, 1, 1, -1], ![0, -2, 4, 0, 0, -3, 0, 3, 2], ![8, 4, 4, 0, -4, 4, -2, -4, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 172) (M := 43) (p := 3) (B := 24)
    (by decide) (by decide) family q coeff_family A (d := 2) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 8)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace172

end Paper60.SectionSeven.Brandt.Eight172
