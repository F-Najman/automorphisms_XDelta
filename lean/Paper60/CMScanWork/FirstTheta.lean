import Paper60.CMScanWork.OddOne

/-! # FirstTheta

For every prime `q ≥ 11`, `θ(q,1) < 1`.

By `OddOne`, `Λ_q(1) = max 4 (2 + √q) = 2 + √q`, so with `x = √q` we need
`(2 + x)(1 + log x) < x² + 1`.  We use the analytic bound `log x ≤ x / e`
(from `log y ≤ y - 1`) together with `e⁻¹ < 0.3678794412`; the resulting
quadratic inequality `x²(1 - 1/e) - x(1 + 2/e) - 1 > 0` holds for all
`x ≥ 33/10`, in particular for `x ≥ √11`. -/

namespace Paper60.CMScanWork.FirstTheta

open Paper60.CMScanSpec

/-- `log x ≤ x · e⁻¹` for `x > 0`. -/
theorem log_le_mul_exp_neg_one {x : ℝ} (hx : 0 < x) : Real.log x ≤ x * Real.exp (-1) := by
  have h := Real.log_le_sub_one_of_pos (mul_pos hx (Real.exp_pos (-1)))
  rw [Real.log_mul hx.ne' (Real.exp_pos _).ne', Real.log_exp] at h
  linarith

/-- The key real inequality: for `x ≥ 0` with `x² ≥ 11`, `(2+x)(1+log x) < x²+1`. -/
theorem key {x : ℝ} (hx0 : 0 ≤ x) (hx2 : 11 ≤ x ^ 2) :
    (2 + x) * (1 + Real.log x) < x ^ 2 + 1 := by
  have hx : (33/10 : ℝ) ≤ x := by nlinarith
  have hxpos : 0 < x := by linarith
  set c := Real.exp (-1) with hc
  have hc1 : c < 0.3678794412 := Real.exp_neg_one_lt_d9
  have hc0 : 0 < c := Real.exp_pos _
  have hlog : Real.log x ≤ x * c := log_le_mul_exp_neg_one hxpos
  have h1 : (2 + x) * (1 + Real.log x) ≤ (2 + x) * (1 + x * c) :=
    mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  -- (1-c)x - (1+2c) ≥ (1-c)(33/10) - (1+2c) > 0
  have hB : (33/10 : ℝ) * ((1 - c) * (33/10) - (1 + 2 * c)) ≤ x * ((1 - c) * x - (1 + 2 * c)) := by
    have : (1 - c) * (33/10) - (1 + 2 * c) ≤ (1 - c) * x - (1 + 2 * c) := by nlinarith
    have h0 : 0 ≤ (1 - c) * (33/10) - (1 + 2 * c) := by norm_num at hc1 ⊢; linarith
    exact mul_le_mul hx this h0 hxpos.le
  have h2 : (2 + x) * (1 + x * c) < x ^ 2 + 1 := by norm_num at hc1; nlinarith
  linarith

theorem result : Paper60.CMScanSpec.Goal.FirstTheta := by
  intro q hq h11
  have hlam : lam q 1 = max 4 (2 + Real.sqrt q) :=
    Paper60.CMScanWork.OddOne.result q hq (by omega)
  have hq11 : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h11
  have hq0 : (0 : ℝ) ≤ (q : ℝ) := by positivity
  set x := Real.sqrt (q : ℝ) with hxdef
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hxsq : x ^ 2 = (q : ℝ) := Real.sq_sqrt hq0
  have hx3 : (3 : ℝ) ≤ x := by nlinarith
  have hmax : max 4 (2 + x) = 2 + x := max_eq_right (by linarith)
  have hlogq : Real.log (q : ℝ) = 2 * Real.log x := by
    rw [← hxsq, Real.log_pow]; push_cast; ring
  have hden : (((q ^ 1 + q ^ (1 - 1) : ℕ)) : ℝ) = x ^ 2 + 1 := by
    rw [hxsq]; push_cast; ring
  have hk := key hx0 (by rw [hxsq]; exact hq11)
  have hpos : 0 < x ^ 2 + 1 := by positivity
  unfold theta kappa
  rw [hlam, hmax, hden, hlogq]
  push_cast
  rw [div_mul_eq_mul_div, div_lt_one hpos]
  have : 1 + 1 * (2 * Real.log x) / 2 = 1 + Real.log x := by ring
  rw [this]
  exact hk

end Paper60.CMScanWork.FirstTheta
