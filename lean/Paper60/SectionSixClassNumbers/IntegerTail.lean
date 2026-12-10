import Paper60.SectionSixClassNumbers.Lemma65
import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The large-discriminant branch of the integer checker (Proposition 6.9)

In `review_cm_exact_integer.c`, `classbound(D)` for `D > HMAX` returns
`(hi * (7 * bits + 20)) / 30 + 1`, where `hi` is the least `m` with `m * m ≥ D`
(that is `(D - 1).sqrt + 1`) and `bits` is the bit length of `D` (that is `D.log2 + 1`).
We show this dominates the class number, using Lemma 6.5, `π > 3`, `log 2 < 7/10`
and `D < 2 ^ bits`.
-/

namespace Paper60.SectionSixClassNumbers

universe u

/-- The ceiling square root used by the checker squares to at least `D`. -/
lemma le_sqrt_pred_succ_sq (D : ℕ) : D ≤ ((D - 1).sqrt + 1) * ((D - 1).sqrt + 1) := by
  have : D - 1 < ((D - 1).sqrt + 1) * ((D - 1).sqrt + 1) := Nat.lt_succ_sqrt (D - 1)
  omega

theorem integerTail :
    ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
      Module.finrank ℚ K = 2 → ∀ D : ℕ, 10 ^ 7 < D →
      NumberField.discr K = -(D : ℤ) →
      NumberField.classNumber K ≤
        (((D - 1).sqrt + 1) * (7 * (D.log2 + 1) + 20)) / 30 + 1 := by
  intro K _ _ _ hK D hD hdisc
  have hD0 : 0 < D := lt_of_le_of_lt (Nat.zero_le _) hD
  have h65 := lemma65.{u} K hK D hD0 hdisc
  set s : ℕ := (D - 1).sqrt + 1 with hs
  set L : ℕ := D.log2 with hL
  -- `√D ≤ s`
  have hsq : Real.sqrt (D : ℝ) ≤ (s : ℝ) := by
    rw [Real.sqrt_le_left (by positivity)]
    have := le_sqrt_pred_succ_sq D
    rw [← hs] at this
    exact_mod_cast (show (D : ℕ) ≤ s ^ 2 by rw [sq]; exact this)
  -- `log D < (L + 1) log 2 < 7 (L + 1) / 10`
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
  -- Real inequality: `30 h ≤ s (7 (L+1) + 20)`.
  have hreal : (NumberField.classNumber K : ℝ) * 30 ≤
      (s : ℝ) * (7 * ((L : ℝ) + 1) + 20) := by
    have hnum : Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 2) ≤
        (s : ℝ) * ((7 * ((L : ℝ) + 1) + 20) / 10) := by
      apply mul_le_mul hsq (by linarith) (by linarith) hs0
    have hdiv : Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 2) / Real.pi ≤
        Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 2) / 3 := by
      apply div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi.le
    have := h65.trans hdiv
    nlinarith
  have hnat : NumberField.classNumber K * 30 ≤ s * (7 * (L + 1) + 20) := by
    exact_mod_cast hreal
  have : NumberField.classNumber K ≤ s * (7 * (L + 1) + 20) / 30 :=
    (Nat.le_div_iff_mul_le (by norm_num)).2 hnat
  omega

end Paper60.SectionSixClassNumbers
