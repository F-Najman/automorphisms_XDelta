import CheckEightInertBase

/-! # The common inert prime 5 at level 183

The lattice data at level 61 come from the Brandt module at 61.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight183

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 61) := ⟨by decide⟩

private def g0 : CountedGram 61 55 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 16, 1; -1, -2, 1, 32]
    !![32, 1, 2, 1; 1, 16, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 61/4, 61/2] ![7, 5, 2, 1]
    [1, 2, 2, 4, 2, 0, 4, 0, 6, 10, 4, 12, 4, 4, 8, 4, 14, 8, 18, 4, 20, 4, 20, 12, 20, 14, 16, 24, 28, 16, 28, 12, 26, 28, 24, 28, 26, 8, 28, 28, 40, 12, 36, 12, 32, 16, 28, 24, 60, 22, 34, 32, 32, 20, 56, 16]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 61 55 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, 0, -1; 1, 8, -1, 0; 0, -1, 8, -2; -1, 0, -2, 16]
    !![16, -2, 0, 1; -2, 8, 1, 0; 0, 1, 8, 1; 1, 0, 1, 4]
    !![1, 1/4, 0, -1/4; 0, 1, -4/31, 1/31; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![4, 31/4, 244/31, 61/4] ![5, 3, 3, 2]
    [1, 0, 2, 0, 4, 2, 4, 4, 6, 4, 8, 4, 12, 6, 10, 12, 12, 8, 14, 12, 14, 16, 18, 8, 24, 10, 12, 16, 20, 12, 32, 8, 22, 12, 20, 16, 40, 20, 28, 24, 32, 18, 40, 20, 40, 38, 30, 20, 48, 22, 38, 28, 38, 20, 48, 28]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 61 55 :=
  checkedPrimeGram <| checkedGram
    !![8, -3, -1, -3; -3, 8, 3, 1; -1, 3, 10, -3; -3, 1, -3, 10]
    !![10, 3, 1, 3; 3, 10, -3, -1; 1, -3, 8, 3; 3, -1, 3, 8]
    !![1, -3/8, -1/8, -3/8; 0, 1, 21/55, -1/55; 0, 0, 1, -3/8; 0, 0, 0, 1]
    ![8, 55/8, 488/55, 61/8] ![4, 4, 3, 3]
    [1, 0, 0, 0, 4, 6, 4, 6, 8, 0, 6, 2, 16, 2, 10, 16, 8, 4, 16, 12, 14, 20, 10, 10, 28, 14, 22, 8, 18, 8, 28, 16, 24, 12, 24, 14, 44, 20, 24, 16, 38, 26, 40, 16, 38, 38, 26, 8, 40, 18, 34, 24, 42, 24, 48, 42]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedGram 61 55 :=
  checkedPrimeGram <| checkedGram
    !![6, -1, -1, -3; -1, 6, 3, 0; -1, 3, 12, 2; -3, 0, 2, 12]
    !![12, 2, 0, 3; 2, 12, -3, 1; 0, -3, 6, -1; 3, 1, -1, 6]
    !![1, -1/6, -1/6, -1/2; 0, 1, 17/35, -3/35; 0, 0, 1, 1/6; 0, 0, 0, 1]
    ![6, 35/6, 366/35, 61/6] ![4, 4, 3, 3]
    [1, 0, 0, 4, 0, 2, 8, 2, 4, 8, 10, 2, 12, 10, 10, 4, 16, 8, 16, 0, 22, 8, 6, 10, 24, 14, 22, 16, 26, 12, 24, 20, 32, 32, 20, 22, 32, 8, 12, 20, 38, 10, 36, 20, 18, 26, 30, 24, 52, 30, 42, 32, 46, 24, 40, 30]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g4 : CountedGram 61 55 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, 0, 0; -1, 12, -4, -1; 0, -4, 12, 3; 0, -1, 3, 16]
    !![32, 3, 1, 0; 3, 6, 2, 0; 1, 2, 6, -1; 0, 0, -1, 4]
    !![1, -1/2, 0, 0; 0, 1, -8/23, -2/23; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 23/2, 244/23, 61/4] ![7, 3, 3, 2]
    [1, 2, 0, 0, 2, 0, 6, 4, 10, 6, 8, 2, 12, 4, 8, 16, 10, 10, 16, 4, 20, 10, 20, 2, 18, 18, 18, 20, 22, 6, 22, 14, 20, 30, 20, 18, 34, 22, 30, 20, 30, 24, 40, 6, 40, 24, 36, 20, 52, 14, 30, 20, 36, 28, 48, 44]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 5 → CountedGram 61 55 := ![g0, g1, g2, g3, g4]

private noncomputable def family (i : Fin 4) : SH (Gamma0 61) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 4) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 4) (n : ℕ) (hn : n ≤ 55) :
    coeffLin 61 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 4) (Fin 4) ℤ :=
  !![1, -2, 2, -1; -3, -1, -2, 1; 1, 0, -1, 0; 0, 0, 0, -3]

private theorem sturm : (Gamma0 61).index ≤ 6 * 11 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 4, ∀ n : Fin (11 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 5 (q i) n = ∑ j : Fin 4, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 61 5 (family i) = ∑ j : Fin 4,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace183 : StrictTraceDelta 183 5 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 3]
  let degrees : Fin 8 → ℕ := ![1, 2, 3, 4, 5, 6, 9, 12]
  let leftInverse : Fin 2 → Fin 4 → Fin 8 → ℤ :=
    ![![![-2, 0, 0, 1, -1, 0, 0, 0], ![1, 0, 0, 0, 1, 0, 0, 0], ![-1, 0, 0, -1, 0, 0, 0, 0], ![0, -2, 0, 1, -1, 0, 0, 0]], ![![1, 2, -1, -1, 1, 2, -1, -1], ![3, 4, 0, -3, 1, -2, 1, 2], ![-2, -2, -1, 0, 0, 0, 0, -1], ![-3, -4, 1, 2, -2, 0, -1, -1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 183) (M := 61) (p := 5) (B := 55)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace183

end Paper60.SectionSeven.Brandt.Eight183
