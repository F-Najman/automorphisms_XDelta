import Paper60.CMScanWork.RatioEstimate
import Paper60.CMScanWork.RatioTail
import Paper60.CMScanWork.OddTwo

/-! # FiniteTheta  (the finite rectangle of Lemma 6.7)

For primes `11 ≤ q < 2000` and `2 ≤ e ≤ 25`, `θ(q,e) ≤ θ(q,1)`.

Instead of the interval tabulation of `review_dfs_bounds.sage`, we give an analytic proof
valid for *all* primes `q ≥ 11` and all `e ≥ 1` (the upper bounds of the rectangle are unused):

* Reduction (`le_theta_one_of`): since `Λ_q(1) = 2+√q` (`OddOne`), `ψ(q^e) = q^{e-1}(q+1)` and
  `1 + e log q/2 ≤ e(1 + log q/2)`, it suffices that `e Λ_q(e) ≤ (2+√q) q^{e-1}`.
* `e = 2`: `Λ_q(2) = q+5+3√q` (`OddTwo`) and `10 + 6√q ≤ q√q` for `q ≥ 11`.
* `3 ≤ e ≤ 6`: dropping the conductor cutoffs (`LocalMonotone`) and using `SplitDominates`,
  `Λ_q(e) ≤ S_e(q) + √q T_e(q)` with the exact polynomials
  `S_e = L(q,e,0,split,0)`, `T_e = L(q,e,1,ram,0)`:
  `S_3 = 4q+12, S_4 = (q+4)^2, S_5 = 4q^2+12q+20, S_6 = q^3+8q^2+16q+24`,
  `T_3 = q+5, T_4 = 3q+7, T_5 = q^2+5q+9, T_6 = 3q^2+7q+11`;
  then `e S_e ≤ 2 q^{e-1}` and `e T_e ≤ q^{e-1}` for `q ≥ 11` (exact ℕ arithmetic).
* `e ≥ 7`: `θ(q,e) ≤ R(q,e) θ(q,1)` (`RatioEstimate`) and `R(q,e) < 1` because
  `11 e (e^2+4e+1) < 10 · 3^{e-1}` for `e ≥ 7` (induction on `e`, using `√q ≥ 3`). -/

namespace Paper60.CMScanWork.FiniteTheta

open Paper60.CMScanSpec

/-! ## Generic facts -/

theorem foldr_max_nonneg (l : List ℝ) : 0 ≤ l.foldr max 0 := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.foldr_cons]; exact le_max_of_le_right ih

theorem lam_nonneg (q e : ℕ) : 0 ≤ lam q e := by
  unfold lam; split_ifs <;> exact foldr_max_nonneg _

theorem theta_one_nonneg (q : ℕ) : 0 ≤ theta q 1 := by
  unfold theta kappa
  apply mul_nonneg (div_nonneg (lam_nonneg q 1) (Nat.cast_nonneg _))
  have : 0 ≤ Real.log (q:ℝ) := Real.log_natCast_nonneg q
  push_cast; linarith

/-- Crude bound: `Λ_q(e) ≤ L(q,e,0,split,0) + √q · L(q,e,1,ram,0)` for odd `q`. -/
theorem lam_le_crude (q e : ℕ) (hq : 2 ≤ q) (hq2 : q ≠ 2) :
    lam q e ≤ (localSum q e 0 .split 0 : ℝ) + Real.sqrt q * (localSum q e 1 .ram 0 : ℝ) := by
  unfold lam
  rw [ite_eq_right_of_eq_false _ _ (eq_false hq2)]
  apply OddKappa.foldr_max_le
  · positivity
  · intro x hx
    simp only [List.mem_map] at hx
    obtain ⟨t, _, rfl⟩ := hx
    unfold oddTerm
    have hU : unram q e t.1 ≤ localSum q e 0 .split 0 := by
      refine (LocalMonotone.unram_le_zero q e _).trans ?_
      unfold unram
      rw [max_eq_left (SplitDominates.splitDominates q e 0 hq)]
    have hR := LocalMonotone.localSum_le_zero q e 1 .ram (if t.2 then 0 else max t.1 1)
    have hU' : (unram q e t.1 : ℝ) ≤ localSum q e 0 .split 0 := by exact_mod_cast hU
    have hR' : (localSum q e 1 .ram (if t.2 then 0 else max t.1 1) : ℝ) ≤
        localSum q e 1 .ram 0 := by exact_mod_cast hR
    have hs : 0 ≤ Real.sqrt (q:ℝ) := Real.sqrt_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left hR' hs]

/-- Reduction of `θ(q,e) ≤ θ(q,1)` to `e Λ_q(e) ≤ (2+√q) q^{e-1}`. -/
theorem le_theta_one_of (q e : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) (he : 1 ≤ e)
    (h : (e:ℝ) * lam q e ≤ (2 + Real.sqrt q) * (q:ℝ)^(e-1)) :
    theta q e ≤ theta q 1 := by
  have hlam1 : lam q 1 = max 4 (2 + Real.sqrt q) := OddOne.result q hq (by omega)
  have hq11 : (11:ℝ) ≤ q := by exact_mod_cast h11
  have hq0 : (0:ℝ) ≤ q := by linarith
  set s := Real.sqrt (q:ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hssq : s^2 = (q:ℝ) := Real.sq_sqrt hq0
  have hs3 : (3:ℝ) ≤ s := by nlinarith
  have hmax : max 4 (2 + s) = 2 + s := max_eq_right (by linarith)
  obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e-1, by omega⟩
  have hden1 : (((q^1 + q^(1-1) : ℕ)) : ℝ) = (q:ℝ) + 1 := by push_cast; ring
  have hdenE : (((q^(m+1) + q^(m+1-1) : ℕ)) : ℝ) = (q:ℝ)^m * ((q:ℝ) + 1) := by
    simp only [Nat.add_sub_cancel]; push_cast; ring
  simp only [Nat.add_sub_cancel] at h
  set A : ℝ := (q:ℝ)^m with hA
  have hApos : 0 < A := by positivity
  set L := Real.log (q:ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog := RatioEstimate.log_factor_le (m+1) (by omega) L
  have hl0 := lam_nonneg q (m+1)
  have h1 : lam q (m+1) * (1 + ((m+1 : ℕ):ℝ) * L / 2) ≤ (2 + s) * A * (1 + L/2) := by
    calc lam q (m+1) * (1 + ((m+1 : ℕ):ℝ) * L / 2)
        ≤ lam q (m+1) * (((m+1 : ℕ):ℝ) * (1 + L/2)) := mul_le_mul_of_nonneg_left hlog hl0
      _ = (((m+1 : ℕ):ℝ) * lam q (m+1)) * (1 + L/2) := by ring
      _ ≤ ((2 + s) * A) * (1 + L/2) := mul_le_mul_of_nonneg_right h (by linarith)
  unfold theta kappa
  rw [hlam1, hmax, hden1, hdenE]
  have hq1 : (0:ℝ) < (q:ℝ) + 1 := by linarith
  have hrhs : (2 + s) / ((q:ℝ) + 1) * (1 + ((1:ℕ):ℝ) * L / 2) =
      ((2 + s) * A * (1 + L/2)) / (A * ((q:ℝ) + 1)) := by
    field_simp; ring
  rw [hrhs, div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right h1 (by positivity)

/-- Version from natural-number bounds on the two local sums. -/
theorem le_theta_one_of_nat (q e : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) (he : 1 ≤ e)
    (hS : e * localSum q e 0 .split 0 ≤ 2 * q^(e-1))
    (hT : e * localSum q e 1 .ram 0 ≤ q^(e-1)) :
    theta q e ≤ theta q 1 := by
  apply le_theta_one_of q e hq h11 he
  have hc := lam_le_crude q e hq.two_le (by omega)
  have hS' : (e:ℝ) * (localSum q e 0 .split 0 : ℝ) ≤ 2 * (q:ℝ)^(e-1) := by exact_mod_cast hS
  have hT' : (e:ℝ) * (localSum q e 1 .ram 0 : ℝ) ≤ (q:ℝ)^(e-1) := by exact_mod_cast hT
  have hs : 0 ≤ Real.sqrt (q:ℝ) := Real.sqrt_nonneg _
  have he0 : (0:ℝ) ≤ e := Nat.cast_nonneg _
  nlinarith [mul_le_mul_of_nonneg_left hc he0, mul_le_mul_of_nonneg_left hT' hs]

/-! ## Exact local sums for `3 ≤ e ≤ 6` -/

section sums
open Finset

theorem S3 (k : ℕ) : localSum (k+1) 3 0 .split 0 = 4*(k+1)+12 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring
theorem T3 (k : ℕ) : localSum (k+1) 3 1 .ram 0 = (k+1)+5 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring
theorem S4 (k : ℕ) : localSum (k+1) 4 0 .split 0 = ((k+1)+4)^2 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring
theorem T4 (k : ℕ) : localSum (k+1) 4 1 .ram 0 = 3*(k+1)+7 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring
theorem S5 (k : ℕ) : localSum (k+1) 5 0 .split 0 = 4*(k+1)^2+12*(k+1)+20 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring
theorem T5 (k : ℕ) : localSum (k+1) 5 1 .ram 0 = (k+1)^2+5*(k+1)+9 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring
theorem S6 (k : ℕ) : localSum (k+1) 6 0 .split 0 = (k+1)^3+8*(k+1)^2+16*(k+1)+24 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring
theorem T6 (k : ℕ) : localSum (k+1) 6 1 .ram 0 = 3*(k+1)^2+7*(k+1)+11 := by
  simp [localSum, sum_range_succ, rho, Paper60.CMScanSpec.multiplicity]; ring

end sums

theorem small_e (q e : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) (he3 : 3 ≤ e) (he6 : e ≤ 6) :
    theta q e ≤ theta q 1 := by
  obtain ⟨t, rfl⟩ : ∃ t, q = (t + 10) + 1 := ⟨q-11, by omega⟩
  apply le_theta_one_of_nat _ e hq h11 (by omega)
  · interval_cases e
    · rw [S3]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]
    · rw [S4]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]
    · rw [S5]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]
    · rw [S6]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]
  · interval_cases e
    · rw [T3]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]
    · rw [T4]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]
    · rw [T5]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]
    · rw [T6]; ring_nf
      nlinarith [Nat.zero_le t, Nat.zero_le (t^2), Nat.zero_le (t^3), Nat.zero_le (t^4), Nat.zero_le (t^5)]

/-! ## `e = 2` -/

theorem e_two (q : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) : theta q 2 ≤ theta q 1 := by
  apply le_theta_one_of q 2 hq h11 (by omega)
  rw [OddTwo.result q hq (by omega)]
  have hq11 : (11:ℝ) ≤ q := by exact_mod_cast h11
  have hs0 : 0 ≤ Real.sqrt (q:ℝ) := Real.sqrt_nonneg _
  have hssq : Real.sqrt (q:ℝ)^2 = (q:ℝ) := Real.sq_sqrt (by linarith)
  have hs3 : (3:ℝ) ≤ Real.sqrt q := by nlinarith
  norm_num
  nlinarith [mul_le_mul_of_nonneg_left hq11 hs0]

/-! ## `e ≥ 7` -/

theorem nat_bound_3_from_7 (e : ℕ) (he : 7 ≤ e) :
    11 * e * (e^2 + 4*e + 1) < 10 * 3^(e-1) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : 3^(n+1-1) = 3 * 3^(n-1) := by
      rw [show n+1-1 = (n-1)+1 by omega, pow_succ]; ring
    rw [hpow]
    have h : 11 * (n+1) * ((n+1)^2 + 4*(n+1) + 1) ≤ 3 * (11 * n * (n^2 + 4*n + 1)) := by
      nlinarith [Nat.mul_le_mul hn hn]
    nlinarith

theorem large_e (q e : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) (he : 7 ≤ e) :
    theta q e ≤ theta q 1 := by
  have hR := RatioEstimate.result q e hq h11 (by omega)
  have hR1 : ratioBound q e < 1 :=
    RatioTail.of_nat q e 3 (by omega) (by norm_num) (by omega) (nat_bound_3_from_7 e he)
  have h0 := theta_one_nonneg q
  nlinarith

/-- `θ(q,e) ≤ θ(q,1)` for every prime `q ≥ 11` and every `e ≥ 1`. -/
theorem theta_le_theta_one (q e : ℕ) (hq : q.Prime) (h11 : 11 ≤ q) (he : 1 ≤ e) :
    theta q e ≤ theta q 1 := by
  rcases (show e = 1 ∨ e = 2 ∨ (3 ≤ e ∧ e ≤ 6) ∨ 7 ≤ e by omega) with h | h | h | h
  · subst h; exact le_rfl
  · subst h; exact e_two q hq h11
  · exact small_e q e hq h11 h.1 h.2
  · exact large_e q e hq h11 h

theorem result : Paper60.CMScanSpec.Goal.FiniteTheta := by
  intro q e hq h11 _ he2 _
  exact theta_le_theta_one q e hq h11 (by omega)

end Paper60.CMScanWork.FiniteTheta
