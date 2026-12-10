import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic

/-! Evaluation of a signed-digit polynomial at an integer base detects zero
when each digit has absolute value below that base. -/

namespace Paper60.IntegerPolynomialPacking

open Polynomial

private theorem eq_zero_of_dvd_lt {a b : ℤ} (h : b ∣ a)
    (hs : a.natAbs < b.natAbs) : a = 0 := by
  by_contra hn
  obtain ⟨k, hk⟩ := h
  have hp : 0 < k.natAbs := by
    by_contra! h
    have hk0 : k = 0 := by simpa using h
    simp [hk, hk0] at hn
  rw [hk, Int.natAbs_mul] at hs
  exact (not_le_of_gt hs) (Nat.le_mul_of_pos_right _ hp)

/-- A zero encoded value with bounded signed coefficients forces every coefficient to vanish. -/
theorem eq_zero_of_eval_eq_zero {p : ℤ[X]} {base : ℤ} (hb : base ≠ 0)
    (hcoeff : ∀ i, (p.coeff i).natAbs < base.natAbs)
    (he : p.eval base = 0) : p = 0 := by
  induction hm : p.natDegree using Nat.strong_induction_on generalizing p with
  | ind m ih =>
    have hs : p.divX.eval base * base + p.coeff 0 = 0 := by
      simpa only [eval_add, eval_mul, eval_X, eval_C, he] using
        congrArg (eval base) (divX_mul_X_add p)
    have hdiv : base ∣ p.coeff 0 := ⟨-p.divX.eval base, by linear_combination hs⟩
    have hc : p.coeff 0 = 0 := eq_zero_of_dvd_lt hdiv (hcoeff 0)
    have hr : p.divX.eval base = 0 := by
      rw [hc, add_zero] at hs
      exact (mul_eq_zero.mp hs).resolve_right hb
    by_cases hz : p.natDegree = 0
    · rw [eq_C_of_natDegree_eq_zero hz, hc, C_0]
    · have hlt : p.divX.natDegree < m := by
        rw [natDegree_divX_eq_natDegree_tsub_one]
        omega
      have hzero : p.divX = 0 := ih _ hlt
        (fun i ↦ by simpa only [coeff_divX] using hcoeff (i+1)) hr rfl
      simpa [hzero, hc] using (divX_mul_X_add p).symm

/-- Monic remainder verification can reduce to a single congruence and a bound
on the integer value of the remainder. -/
theorem eval_remainder_eq_zero_of_dvd {p q : ℤ[X]} {base : ℤ}
    (hdiv : q.eval base ∣ p.eval base)
    (habs : ((p %ₘ q).eval base).natAbs < (q.eval base).natAbs) :
    (p %ₘ q).eval base = 0 := by
  have hd : q.eval base ∣ (p %ₘ q).eval base - p.eval base := by
    obtain ⟨r, hr⟩ := dvd_modByMonic_sub p q
    exact ⟨r.eval base, by simpa using congrArg (eval base) hr⟩
  have hz : q.eval base ∣ (p %ₘ q).eval base :=
    (dvd_add hd hdiv).trans (by rw [sub_add_cancel])
  exact eq_zero_of_dvd_lt hz habs

private theorem natAbs_sum_le {ι : Type*} (s : Finset ι) (f : ι → ℤ) :
    (∑ i ∈ s, f i).natAbs ≤ ∑ i ∈ s, (f i).natAbs := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    simp only [Finset.sum_insert hj]
    exact (Int.natAbs_add_le _ _).trans (Nat.add_le_add_left ih _)

/-- A crude geometric bound, which suffices when successive slots in the
integer encoding are separated by several unused powers of the base. -/
theorem natAbs_eval_le {p : ℤ[X]} {base : ℤ} {d c : ℕ}
    (hb : 1 ≤ base.natAbs) (hd : p.natDegree ≤ d)
    (hc : ∀ j, (p.coeff j).natAbs ≤ c) :
    (p.eval base).natAbs ≤ (d+1) * (c * base.natAbs^d) := by
  rw [eval_eq_sum_range' (by omega : p.natDegree < d+1)]
  refine (natAbs_sum_le _ _).trans ?_
  calc
    ∑ i ∈ Finset.range (d+1), (p.coeff i * base^i).natAbs ≤
      ∑ i ∈ Finset.range (d+1), c * base.natAbs^d := by
      apply Finset.sum_le_sum
      intro i hi
      rw [Int.natAbs_mul, Int.natAbs_pow]
      exact Nat.mul_le_mul (hc i) (Nat.pow_le_pow_right (by omega) (by
        have := Finset.mem_range.mp hi
        omega))
    _ = _ := by simp

end Paper60.IntegerPolynomialPacking
