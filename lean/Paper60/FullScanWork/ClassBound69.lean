import Paper60.CMScanWork.WholeClass
import Paper60.FullScanWork.Disc69
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace

/-! # A uniform class-number bound for the integer scan

`classBound_le_formula` : for every `D > 0` with `-D` fundamental,
`classBound D ≤ formulaH D := ⌊(⌈√D⌉ (7 · bitlength D + 20))/30⌋ + 1`, the expression used by
`review_cm_exact_integer.c` above `10^7`.  Below `10^7`, `classBound D` is the class number of
the model field `ℚ(√m)` with discriminant `-D` (`exists_field`), and Lemma 6.5 applies to
every imaginary quadratic field (the proof of `integerTail` only uses `0 < D`). -/

namespace Paper60.FullScanWork.ClassBound69

open Paper60.CMScanSpec Module NumberField

universe u

def formulaH (D : ℕ) : ℕ := (((D - 1).sqrt + 1) * (7 * (D.log2 + 1) + 20)) / 30 + 1

theorem formula_bound (K : Type u) [Field K] [NumberField K] [IsTotallyComplex K]
    (hK : finrank ℚ K = 2) (D : ℕ) (hD0 : 0 < D) (hdisc : discr K = -(D : ℤ)) :
    classNumber K ≤ formulaH D := by
  have h65 := Paper60.SectionSixClassNumbers.lemma65.{u} K hK D hD0 hdisc
  unfold formulaH
  set s : ℕ := (D - 1).sqrt + 1 with hs
  set L : ℕ := D.log2 with hL
  have hsq : Real.sqrt (D : ℝ) ≤ (s : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have := Paper60.SectionSixClassNumbers.le_sqrt_pred_succ_sq D
    rw [← hs] at this
    exact_mod_cast (show (D : ℕ) ≤ s ^ 2 by rw [sq]; exact this)
  have hpow : D < 2 ^ (L + 1) := Nat.lt_log2_self
  have hlog : Real.log (D : ℝ) ≤ 7 * ((L : ℝ) + 1) / 10 := by
    have hDpos : (0 : ℝ) < D := by exact_mod_cast hD0
    have h1 : Real.log (D : ℝ) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
      Real.log_le_log hDpos (by exact_mod_cast hpow.le)
    rw [Real.log_pow] at h1
    have h2 := Real.log_two_lt_d9
    have hL0 : (0 : ℝ) ≤ L := by positivity
    push_cast at h1
    nlinarith
  have hlogD : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg (by exact_mod_cast hD0)
  have hpi := Real.pi_gt_three
  have hs0 : (0 : ℝ) ≤ s := by positivity
  have hreal : (classNumber K : ℝ) * 30 ≤ (s : ℝ) * (7 * ((L : ℝ) + 1) + 20) := by
    have hnum : Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 2) ≤
        (s : ℝ) * ((7 * ((L : ℝ) + 1) + 20) / 10) := by
      apply mul_le_mul hsq (by linarith) (by linarith) hs0
    have hdiv : Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 2) / Real.pi ≤
        Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 2) / 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    have := h65.trans hdiv
    nlinarith
  have hnat : classNumber K * 30 ≤ s * (7 * (L + 1) + 20) := by exact_mod_cast hreal
  have : classNumber K ≤ s * (7 * (L + 1) + 20) / 30 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 hnat
  omega

/-- The model field `ℚ(√(-n))`. -/
abbrev Kn (n : ℕ) : Type := QuadraticAlgebra ℚ ((-(n : ℤ) : ℤ) : ℚ) 0

theorem kn_facts (n : ℕ) [NeZero n] : finrank ℚ (Kn n) = 2 ∧ IsTotallyComplex (Kn n) :=
  ⟨QuadraticAlgebra.finrank_eq_two _ _,
    QuadraticAlgebra.isTotallyComplex_iff.mpr (by simpa using NeZero.pos n)⟩

theorem exists_field (D : ℕ) (hf : Int.IsFundamentalDiscr (-(D:ℤ))) :
    ∃ n : ℕ, ∃ _ : NeZero n, discr (Kn n) = -(D : ℤ) := by
  obtain ⟨d, hodd, hsq, hD⟩ := (Disc69.fund_iff D).mp hf
  have hd0 : 0 < d := hodd.pos
  rcases hD with ⟨rfl, h3⟩ | ⟨rfl, h1⟩ | rfl
  · haveI : NeZero D := ⟨by omega⟩
    refine ⟨D, inferInstance, ?_⟩
    exact QuadraticAlgebra.discr_eq_of_mod_four_eq_one (Int.squarefree_natCast.mpr hsq).neg
      (by omega)
  · haveI : NeZero d := ⟨by omega⟩
    refine ⟨d, inferInstance, ?_⟩
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one
      (Int.squarefree_natCast.mpr hsq).neg (by omega)]
    push_cast; ring
  · haveI : NeZero (2 * d) := ⟨by omega⟩
    refine ⟨2 * d, inferInstance, ?_⟩
    have hsq2 : Squarefree (2 * d) := by
      rw [Nat.squarefree_mul_iff]
      exact ⟨Nat.coprime_two_left.mpr hodd, Nat.prime_two.squarefree, hsq⟩
    rw [QuadraticAlgebra.discr_eq_four_mul_of_mod_four_ne_one
      (Int.squarefree_natCast.mpr hsq2).neg (by have := Nat.odd_iff.mp hodd; push_cast; omega)]
    push_cast; ring

theorem classBound_le_formula (D : ℕ) (hD0 : 0 < D) (hf : Int.IsFundamentalDiscr (-(D:ℤ))) :
    classBound D ≤ formulaH D := by
  by_cases h7 : D ≤ 10^7
  · obtain ⟨n, _, hdisc⟩ := exists_field D hf
    obtain ⟨hK, hTC⟩ := kn_facts n
    have hW := (CMScanWork.WholeClass.result.{0} (Kn n) hK D hD0 hdisc).2 h7
    rw [hW]
    exact formula_bound.{0} (Kn n) hK D hD0 hdisc
  · simp only [classBound, h7, ↓reduceIte, formulaH, le_refl]

end Paper60.FullScanWork.ClassBound69
