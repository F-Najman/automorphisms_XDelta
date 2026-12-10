import Paper60.CMScanTargets

/-! # RatioTail

`R(q,e) = 11/10 · e (e²+4e+1) q^{-(e-1)/2} < 1` whenever `q ≥ 11`, `e ≥ 2` and
(`q ≥ 2000` or `e ≥ 26`).

Following the proof of Lemma 6.7: with `s = √q`, `q^{-(e-1)/2} = s^{-(e-1)}`, so the
claim is `11 e (e²+4e+1) < 10 s^{e-1}`.  The map `e ↦ e(e²+4e+1)/c^{e-1}` is decreasing
(the ratio of consecutive terms is `(e+1)/e · (e²+6e+6)/(e²+4e+1) · c⁻¹ ≤ 3/2·22/13·c⁻¹`),
so it suffices to check the corners.
* `q ≥ 2000`: `s ≥ 44`, and `11 e (e²+4e+1) < 10 · 44^{e-1}` for `e ≥ 2`
  (corner `e = 2`: `286 < 440`).
* `e ≥ 26`: `s ≥ 3` (as `q ≥ 11 ≥ 9`), and `11 e (e²+4e+1) < 10 · 3^{e-1}` for `e ≥ 26`
  (corner `e = 26`: `223366 < 10 · 3^25`).
Both are proved by induction on `e` with exact natural-number arithmetic. -/

namespace Paper60.CMScanWork.RatioTail

open Paper60.CMScanSpec

/-- Corner `q = 2000` (via `√q ≥ 44`), monotone in `e ≥ 2`. -/
theorem nat_bound_44 (e : ℕ) (he : 2 ≤ e) :
    11 * e * (e^2 + 4*e + 1) < 10 * 44^(e-1) := by
  induction e, he using Nat.le_induction with
  | base => norm_num
  | succ n hn ih =>
    have hpow : 44^(n+1-1) = 44 * 44^(n-1) := by
      rw [show n+1-1 = (n-1)+1 by omega, pow_succ]; ring
    rw [hpow]
    have h : 11 * (n+1) * ((n+1)^2 + 4*(n+1) + 1) ≤ 44 * (11 * n * (n^2 + 4*n + 1)) := by
      nlinarith [Nat.mul_le_mul hn hn]
    nlinarith

/-- Corner `e = 26` (via `√q ≥ 3`), monotone in `e ≥ 26`. -/
theorem nat_bound_3 (e : ℕ) (he : 26 ≤ e) :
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

/-- `q^{-(e-1)/2} = ((√q)^(e-1))⁻¹` for `q ≥ 0`, `e ≥ 1`. -/
theorem rpow_eq (q : ℝ) (hq : 0 ≤ q) (e : ℕ) (he : 1 ≤ e) :
    q ^ (-((e:ℝ) - 1) / 2) = ((Real.sqrt q) ^ (e-1))⁻¹ := by
  have hcast : ((e:ℝ) - 1) = ((e-1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub he]; simp
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hq, ← Real.rpow_neg hq,
    hcast]
  congr 1; ring

/-- Reduction: if `11 e (e²+4e+1) < 10 c^(e-1)` with `0 < c ≤ √q`, then `R(q,e) < 1`. -/
theorem of_nat (q e c : ℕ) (he : 1 ≤ e) (hc : 0 < c) (hcq : c^2 ≤ q)
    (h : 11 * e * (e^2 + 4*e + 1) < 10 * c^(e-1)) : ratioBound q e < 1 := by
  unfold ratioBound
  have hq0 : (0:ℝ) ≤ q := Nat.cast_nonneg _
  rw [rpow_eq _ hq0 e he]
  have hcs : (c:ℝ) ≤ Real.sqrt q := by
    apply Real.le_sqrt_of_sq_le; exact_mod_cast hcq
  have hc0 : (0:ℝ) < c := by exact_mod_cast hc
  have hpow : (c:ℝ)^(e-1) ≤ (Real.sqrt q)^(e-1) := pow_le_pow_left₀ hc0.le hcs _
  have hpos : (0:ℝ) < (c:ℝ)^(e-1) := pow_pos hc0 _
  have hspos : (0:ℝ) < (Real.sqrt q)^(e-1) := lt_of_lt_of_le hpos hpow
  have hR : (11:ℝ) * e * ((e:ℝ)^2 + 4*e + 1) < 10 * (c:ℝ)^(e-1) := by exact_mod_cast h
  rw [← div_eq_mul_inv, div_lt_one hspos]
  nlinarith

theorem result : Paper60.CMScanSpec.Goal.RatioTail := by
  intro q e h11 he hcase
  rcases hcase with hq | he26
  · exact of_nat q e 44 (by omega) (by norm_num) (by omega) (nat_bound_44 e he)
  · exact of_nat q e 3 (by omega) (by norm_num) (by omega) (nat_bound_3 e he26)

end Paper60.CMScanWork.RatioTail
