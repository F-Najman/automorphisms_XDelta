import CheckEightInertBase

/-! # The common inert prime 3 at level 74

The lattice data at level 37 come from the Brandt module at 37.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight74

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

local instance : Fact (Nat.Prime 37) := ⟨by decide⟩

private def g0 : CountedGram 37 21 :=
  checkedPrimeGram <| checkedGram
    !![2, 0, -1, -1; 0, 4, -1, -2; -1, -1, 10, 1; -1, -2, 1, 20]
    !![20, 1, 2, 1; 1, 10, 1, 1; 2, 1, 4, 0; 1, 1, 0, 2]
    !![1, 0, -1/2, -1/2; 0, 1, -1/4, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![2, 4, 37/4, 37/2] ![4, 3, 2, 1]
    [1, 2, 2, 4, 2, 4, 8, 4, 10, 6, 12, 12, 16, 4, 16, 16, 26, 20, 26, 16, 28, 20]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedGram 37 21 :=
  checkedPrimeGram <| checkedGram
    !![4, 1, -1, -1; 1, 6, -3, -1; -1, -3, 8, -1; -1, -1, -1, 10]
    !![10, -1, 1, 1; -1, 8, 3, 1; 1, 3, 6, 1; 1, 1, 1, 4]
    !![1, 1/4, -1/4, -1/4; 0, 1, -11/23, -3/23; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![4, 23/4, 148/23, 37/4] ![3, 3, 2, 2]
    [1, 0, 2, 2, 6, 4, 8, 6, 10, 10, 12, 6, 20, 12, 16, 16, 18, 8, 26, 12, 28, 22]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedGram 37 21 :=
  checkedPrimeGram <| checkedGram
    !![2, -1, -1, 0; -1, 8, 4, -1; -1, 4, 12, 2; 0, -1, 2, 10]
    !![20, 2, 1, 0; 2, 6, -2, 1; 1, -2, 4, -1; 0, 1, -1, 4]
    !![1, -1/2, -1/2, 0; 0, 1, 7/15, -2/15; 0, 0, 1, 1/4; 0, 0, 0, 1]
    ![2, 15/2, 148/15, 37/4] ![4, 2, 2, 2]
    [1, 2, 0, 0, 6, 2, 14, 4, 10, 14, 16, 4, 12, 6, 18, 22, 18, 14, 14, 14, 24, 24]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 3 → CountedGram 37 21 := ![g0, g1, g2]

private noncomputable def family (i : Fin 2) : SH (Gamma0 37) :=
  thetaDiff (grams i.succ) (grams 0)

private def q (i : Fin 2) : ℕ → ℤ := countDiff (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 2) (n : ℕ) (hn : n ≤ 21) :
    coeffLin 37 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiff _ _ hn

private def A : Matrix (Fin 2) (Fin 2) ℤ :=
  !![1, 2; 0, -3]

private theorem sturm : (Gamma0 37).index ≤ 6 * 7 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 2, ∀ n : Fin (7 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 3 (q i) n = ∑ j : Fin 2, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 37 3 (family i) = ∑ j : Fin 2,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace74 : StrictTraceDelta 74 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 2]
  let degrees : Fin 4 → ℕ := ![1, 2, 3, 4]
  let leftInverse : Fin 2 → Fin 2 → Fin 4 → ℤ :=
    ![![![-2, 0, 0, 0], ![1, 0, -1, 0]], ![![-1, -2, 1, 0], ![-2, 0, -2, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 74) (M := 37) (p := 3) (B := 21)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace74

theorem strictTrace185 : StrictTraceDelta 185 3 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 5]
  let degrees : Fin 4 → ℕ := ![1, 2, 5, 10]
  let leftInverse : Fin 2 → Fin 2 → Fin 4 → ℤ :=
    ![![![-1, 0, 0, 0], ![0, -1, 0, 0]], ![![0, 1, -1, 0], ![0, -2, 0, -1]]]
  exact fixedTrace_of_degeneracy_scaled (N := 185) (M := 37) (p := 3) (B := 21)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 2)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace185

end Paper60.SectionSeven.Brandt.Eight74
