import Mathlib.NumberTheory.NumberField.ClassNumber
import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.Real.Pi.Bounds
import TauCeti.NumberTheory.NumberField.Quadratic.DedekindZeta
import TauCeti.NumberTheory.ClassNumberOne.HeegnerNumbers

/-!
# Lemma 6.5 of Paper 60

For an imaginary quadratic field `K` of discriminant `-D` (every negative fundamental
discriminant, including `-3` and `-4`), `h(K) ≤ √D (log D + 2) / π`.
-/

namespace Paper60.SectionSixClassNumbers

universe u

/-- **Lemma 6.5.** -/
theorem lemma65 :
    ∀ (K : Type u) [Field K] [NumberField K] [NumberField.IsTotallyComplex K],
      Module.finrank ℚ K = 2 → ∀ D : ℕ, 0 < D →
      NumberField.discr K = -(D : ℤ) →
      (NumberField.classNumber K : ℝ) ≤
        Real.sqrt (D : ℝ) * (Real.log (D : ℝ) + 2) / Real.pi := by
  intro K _ _ _ hK D hD hdisc
  have hD1 : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hlog : 0 ≤ Real.log (D : ℝ) := Real.log_nonneg hD1
  by_cases h34 : D = 3 ∨ D = 4
  · -- The two exceptional discriminants: class number one.
    have hmem : D ∈ TauCeti.heegnerDiscriminants := by
      rw [TauCeti.mem_heegnerDiscriminants]; omega
    rw [TauCeti.NumberField.classNumber_eq_one_of_mem_heegnerDiscriminants hK hdisc hmem]
    have hD3 : (3 : ℝ) ≤ D := by
      rcases h34 with h | h <;> subst h <;> norm_num
    have hsqrt : (8 / 5 : ℝ) ≤ Real.sqrt (D : ℝ) := by
      rw [Real.le_sqrt (by norm_num) (by linarith)]
      linarith
    rw [Nat.cast_one, le_div_iff₀ Real.pi_pos, one_mul]
    have hpi := Real.pi_lt_d2
    nlinarith
  · -- The generic case, from the analytic class number bound.
    have h3 : NumberField.discr K ≠ -3 := by
      rw [hdisc]; omega
    have h4 : NumberField.discr K ≠ -4 := by
      rw [hdisc]; omega
    have h := TauCeti.NumberField.classNumber_le_sqrt_mul_one_add_log_of_discr_ne hK h3 h4
    have habs : |((NumberField.discr K : ℤ) : ℝ)| = (D : ℝ) := by
      rw [hdisc]; push_cast; rw [abs_neg, Nat.abs_cast]
    rw [habs] at h
    refine h.trans ?_
    rw [add_comm (Real.log (D : ℝ)) 2]
    gcongr
    norm_num
