import CheckEightInertBase

/-! # The common inert prime 7 at level 170

The lattice data at level 34 come from the Brandt module at 17.
As in `scripts/brandt`, the shell counts and the Hecke matrix are checked in Lean.
-/

namespace Paper60.SectionSeven.Brandt.Eight170

open CongruenceSubgroup Paper60.IndependentWork.HeckeInclusion Paper60.SectionSeven.Residual
open Paper60.CharacterHeckeWork.Hecke510 (coeffLin)
open Paper60.CharacterHeckeWork.ResidualTraceAssembly
open scoped Matrix

set_option maxHeartbeats 0
set_option maxRecDepth 100000

private def g0 : CountedLevelGram 34 63 :=
  checkedGram
    !![2, 0, -1, -1; 0, 6, -1, 1; -1, -1, 12, 6; -1, 1, 6, 12]
    !![18, 0, 1, 1; 0, 6, 1, -1; 1, 1, 4, -2; 1, -1, -2, 4]
    !![1, 0, -1/2, -1/2; 0, 1, -1/6, 1/6; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 6, 34/3, 17/2] ![8, 4, 3, 3]
    [1, 2, 0, 2, 6, 0, 10, 10, 20, 2, 20, 6, 26, 4, 10, 12, 26, 2, 40, 4, 40, 16, 30, 18, 58, 14, 40, 20, 50, 24, 60, 22, 56, 24, 0, 12, 86, 16, 60, 28, 76, 12, 80, 28, 78, 48, 50, 24, 122, 42, 80, 2, 92, 36, 100, 36, 138, 40, 60, 12, 156, 16, 70, 34]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g1 : CountedLevelGram 34 63 :=
  checkedGram
    !![4, 2, -1, 1; 2, 4, -1, -1; -1, -1, 6, 0; 1, -1, 0, 18]
    !![12, -6, 1, -1; -6, 12, 1, 1; 1, 1, 6, 0; -1, 1, 0, 2]
    !![1, 1/2, -1/4, 1/4; 0, 1, -1/6, -1/2; 0, 0, 1, 0; 0, 0, 0, 1]
    ![4, 3, 17/3, 17] ![6, 6, 4, 2]
    [1, 0, 6, 2, 4, 4, 10, 2, 10, 8, 8, 6, 26, 8, 34, 12, 40, 0, 22, 12, 44, 16, 30, 10, 58, 16, 28, 20, 42, 12, 60, 14, 62, 24, 6, 28, 92, 20, 36, 28, 96, 24, 80, 20, 78, 36, 74, 24, 122, 24, 74, 2, 96, 24, 100, 36, 98, 40, 96, 36, 156, 36, 94, 58]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g2 : CountedLevelGram 34 63 :=
  checkedGram
    !![4, -1, -2, 1; -1, 6, 3, 2; -2, 3, 8, -1; 1, 2, -1, 10]
    !![10, 1, 2, -1; 1, 8, -3, -2; 2, -3, 6, 1; -1, -2, 1, 4]
    !![1, -1/4, -1/2, 1/4; 0, 1, 10/23, 9/23; 0, 0, 1, -1/4; 0, 0, 0, 1]
    ![4, 23/4, 136/23, 17/2] ![6, 5, 4, 3]
    [1, 0, 2, 2, 8, 4, 10, 2, 14, 8, 16, 6, 26, 8, 18, 12, 28, 0, 34, 12, 36, 16, 30, 10, 58, 16, 36, 20, 58, 12, 60, 14, 66, 24, 2, 28, 80, 20, 52, 28, 88, 24, 80, 20, 78, 36, 58, 24, 122, 24, 78, 2, 88, 24, 100, 36, 114, 40, 72, 36, 156, 36, 78, 58]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def g3 : CountedLevelGram 34 63 :=
  checkedGram
    !![2, 1, 0, -1; 1, 4, -1, -1; 0, -1, 10, 5; -1, -1, 5, 20]
    !![20, -5, -1, 1; -5, 10, 1, 0; -1, 1, 4, -1; 1, 0, -1, 2]
    !![1, 1/2, 0, -1/2; 0, 1, -2/7, -1/7; 0, 0, 1, 1/2; 0, 0, 0, 1]
    ![2, 7/2, 68/7, 17] ![8, 6, 3, 2]
    [1, 2, 4, 0, 6, 2, 8, 2, 16, 6, 14, 12, 24, 8, 18, 12, 34, 0, 32, 4, 42, 24, 36, 14, 56, 10, 36, 24, 42, 18, 60, 14, 60, 12, 2, 20, 90, 14, 44, 24, 86, 24, 88, 32, 84, 42, 62, 24, 120, 42, 72, 4, 96, 24, 104, 36, 114, 48, 78, 24, 156, 22, 78, 42]
    (by repeat' first | apply And.intro | decide +kernel | (intro i j; fin_cases i <;> fin_cases j <;> decide +kernel))
    (by simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]; rfl)
    (by decide +kernel)

private def grams : Fin 4 → CountedLevelGram 34 63 := ![g0, g1, g2, g3]

private def iso0 : IsoCert g0.G g1.G 34 where
  U := !![457532, 228766, 584647, -275128; 0, -228766, 131936, -581879; -83521, 668168, -105318, -223230; 0, 584647, 0, 112376]
  V := !![14, 14, 1, 16; 0, 6, -2, -15; 17, 0, -6, 14; 0, 17, 0, -14]
  Y := !![8511870760, -39015351424, 22017078896, -3094128792; 0, 206331143088, -55028194064, -9392162448; 0, 0, 15766288648, -16246740744; 0, 0, 0, 32056165532]
  E₁ := !![480719, 91202, -103173, 468408; 65968, -331310, -9826, 394850; -87050, -28094, -23175, -285532; 0, 159361, -34391, -304205]
  E₂ := !![185939, 294780, 291966, -306568; 4913, -337607, 29478, -139131; 243505, 237208, 310909, -51898; 0, -355120, 65968, -337212]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso1 : IsoCert g0.G g2.G 34 where
  U := !![457532, 386743, 513287, -243085; 0, -417664, -340953, -153072; -83521, -501126, 398333, 120273; 0, 0, 0, 1]
  V := !![14, 9, 13, 5; 17, -15, 6, 3; 0, 17, -14, 6; 0, 0, 0, 1]
  Y := !![8511870760, 31848463544, -2864593432, -12679391792; 0, 63652002616, -30742920632, -21249982728; 0, 0, 43987621856, 22811137608; 0, 0, 0, 7759552896]
  E₁ := !![381767, 207133, 31834, 184839; -208832, 13787, 66687, -101523; -284954, 398143, -284388, 17332; 0, 0, 0, 0]
  E₂ := !![156461, -142918, 273405, -94626; 214027, 289201, 477358, -32786; 34391, -2486, -334496, -126060; 0, 0, 0, 0]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def iso2 : IsoCert g0.G g3.G 34 where
  U := !![1, 292324, -105821, -609464; 0, -400832, 480946, 546463; 0, 584647, 540047, 5033; 0, 0, 584647, 112376]
  V := !![1, 10, -12, -15; 0, -3, -11, 15; 0, 0, -2, -11; 0, 17, 0, -14]
  Y := !![0, 0, -39304, -39304; 0, 78875404764, 119270817888, -37693046952; 0, 0, 192376179280, 108311526352; 0, 0, 0, 43436560124]
  E₁ := !![0, -330525, -88351, 414158; 0, 308599, 101390, -557452; 0, -49070, -220918, 81139; 0, 56188, -34391, -235423]
  E₂ := !![0, -315640, -310195, 91445; 0, -153783, 40775, -268; 0, -34391, -220918, -36653; 0, -200416, -264, 226959]
  quad := by decide +kernel
  inv₁ := by decide +kernel
  inv₂ := by decide +kernel

private def isos : (i : Fin 3) → IsoCert (grams 0).G (grams i.succ).G 34
  | ⟨0, _⟩ => iso0
  | ⟨1, _⟩ => iso1
  | ⟨2, _⟩ => iso2
  | ⟨k + 3, h⟩ => absurd h (by omega)

private noncomputable def family (i : Fin 3) : SH (Gamma0 34) :=
  thetaDiffL (grams i.succ) (grams 0) (isos i)

private def q (i : Fin 3) : ℕ → ℤ := countDiffL (grams i.succ) (grams 0)

private theorem coeff_family (i : Fin 3) (n : ℕ) (hn : n ≤ 63) :
    coeffLin 34 n (family i) = (q i n : ℂ) :=
  coeffLin_thetaDiffL _ _ _ hn

private def A : Matrix (Fin 3) (Fin 3) ℤ :=
  !![4, 0, 4; 0, 4, 0; 0, 0, -4]

private theorem sturm : (Gamma0 34).index ≤ 6 * 9 := by
  rw [Paper60.IndependentWork.GenusEnumeration.index_Gamma0_eq_psiB]
  decide +kernel

private theorem check : ∀ i : Fin 3, ∀ n : Fin (9 + 1),
    ((1 : ℕ) : ℤ) * heckeCoefficient 7 (q i) n = ∑ j : Fin 3, A j i * q j n := by
  decide +kernel

private theorem action :
    ∀ i, heckeGamma0 34 7 (family i) = ∑ j : Fin 3,
      ((A j i : ℂ) / ((1 : ℕ) : ℂ)) • family j :=
  hecke_eq_of_jet_scaled sturm (by decide) (by decide) family q
    (fun i n h ↦ coeff_family i n (by omega)) A (by decide) check

theorem strictTrace170 : StrictTraceDelta 170 7 := by
  intro _ _
  let ds : Fin 2 → ℕ := ![1, 5]
  let degrees : Fin 6 → ℕ := ![1, 2, 3, 5, 10, 15]
  let leftInverse : Fin 2 → Fin 3 → Fin 6 → ℤ :=
    ![![![1, 1, 2, 0, 0, 0], ![-3, -1, -2, 0, 0, 0], ![0, 0, -2, 0, 0, 0]], ![![2, 2, 2, 1, 1, 2], ![-6, -2, -4, -3, -1, -2], ![0, 0, 0, 0, 0, -2]]]
  exact fixedTrace_of_degeneracy_scaled (N := 170) (M := 34) (p := 7) (B := 63)
    (by decide) (by decide) family q coeff_family A (d := 1) (by decide) action
    ds (by decide) (by decide) degrees (by decide)
    (fun i j ↦ leftInverse i.1 i.2 j) (c := 4)
    (by decide) (by decide +kernel) (by decide +kernel)

#print axioms strictTrace170

end Paper60.SectionSeven.Brandt.Eight170
