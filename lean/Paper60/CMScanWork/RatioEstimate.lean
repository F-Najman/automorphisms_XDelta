import Paper60.CMScanWork.OddKappa
import Paper60.CMScanWork.OddOne

/-! # RatioEstimate

For primes `q ≥ 11` and `e ≥ 2`, `θ(q,e) ≤ R(q,e) · θ(q,1)` where
`R(q,e) = 11/10 · e (e²+4e+1) q^{-(e-1)/2}`.

Following the manuscript (proof of Lemma 6.7): by Lemma 6.6 (`OddKappa`)
`κ(q,e) ≤ (e²+4e+1)/(1-1/q) · q^{-e/2}`; by `OddOne`, `Λ_q(1) = 2 + √q`, so
`κ(q,1) = (2+√q)/(q+1)`.  The log factors compare exactly:
`1 + e log q / 2 ≤ e (1 + log q / 2)` since `e ≥ 1` and `log q ≥ 0`.
Finally, with `s = √q ≥ 3`, `q^{-1/2}/(1-1/q) = s/(s²-1) ≤ 11/10 · (2+s)/(s²+1)`,
which is the polynomial inequality `s(s²+1) ≤ 11/10 (2+s)(s²-1)`. -/

namespace Paper60.CMScanWork.RatioEstimate

open Paper60.CMScanSpec

/-- Exact comparison of the log factors. -/
theorem log_factor_le (e : ℕ) (he : 1 ≤ e) (L : ℝ) :
    1 + (e:ℝ) * L / 2 ≤ (e:ℝ) * (1 + L / 2) := by
  have : (1:ℝ) ≤ e := by exact_mod_cast he
  nlinarith

/-- The elementary inequality `s/(s²-1) ≤ 11/10 · (2+s)/(s²+1)` for `s ≥ 3`. -/
theorem key (s : ℝ) (hs : 3 ≤ s) :
    s / (s^2 - 1) ≤ 11/10 * ((2 + s) / (s^2 + 1)) := by
  have h1 : 0 < s^2 - 1 := by nlinarith
  have h2 : 0 < s^2 + 1 := by positivity
  rw [mul_div_assoc', div_le_div_iff₀ h1 h2]
  nlinarith [mul_nonneg (by linarith : (0:ℝ) ≤ s - 3) (by linarith : (0:ℝ) ≤ s),
    mul_nonneg (mul_nonneg (by linarith : (0:ℝ) ≤ s - 3) (by linarith : (0:ℝ) ≤ s))
      (by linarith : (0:ℝ) ≤ s)]

theorem result : Paper60.CMScanSpec.Goal.RatioEstimate := by
  intro q e hq h11 he
  have hq2 : q ≠ 2 := by omega
  have hk := Paper60.CMScanWork.OddKappa.result q e hq hq2 (by omega)
  have hlam : lam q 1 = max 4 (2 + Real.sqrt q) :=
    Paper60.CMScanWork.OddOne.result q hq hq2
  have hq11 : (11 : ℝ) ≤ (q : ℝ) := by exact_mod_cast h11
  have hq0 : (0 : ℝ) < (q : ℝ) := by linarith
  set s := Real.sqrt (q : ℝ) with hsdef
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have hssq : s ^ 2 = (q : ℝ) := Real.sq_sqrt hq0.le
  have hs3 : (3 : ℝ) ≤ s := by nlinarith
  have hspos : 0 < s := by linarith
  have hmax : max 4 (2 + s) = 2 + s := max_eq_right (by linarith)
  have hden : (((q ^ 1 + q ^ (1 - 1) : ℕ)) : ℝ) = s ^ 2 + 1 := by
    rw [hssq]; push_cast; ring
  -- kappa q 1
  have hk1 : kappa q 1 = (2 + s) / (s^2 + 1) := by
    unfold kappa; rw [hlam, hmax, hden]
  -- split the exponent
  set A : ℝ := (q:ℝ) ^ (-((e:ℝ) - 1) / 2) with hA
  have hA0 : 0 ≤ A := Real.rpow_nonneg hq0.le _
  have hsplit : (q:ℝ) ^ (-(e:ℝ) / 2) = A * s⁻¹ := by
    have : -(e:ℝ) / 2 = -((e:ℝ) - 1) / 2 + (-(1/2 : ℝ)) := by ring
    rw [this, Real.rpow_add hq0, Real.rpow_neg hq0.le, hsdef, Real.sqrt_eq_rpow]
  -- the factor 1/(1-1/q)
  have hfac : (1:ℝ) / (1 - 1 / (q:ℝ)) * s⁻¹ = s / (s^2 - 1) := by
    rw [← hssq]
    have h1 : s^2 - 1 ≠ 0 := by nlinarith
    field_simp
  set L := Real.log (q:ℝ) with hL
  have hL0 : 0 ≤ L := Real.log_nonneg (by linarith)
  have hlog := log_factor_le e (by omega) L
  set P : ℝ := ((e:ℝ) + 1) ^ 2 + 2 * e with hP
  have hP0 : 0 ≤ P := by positivity
  have hPe : P = (e:ℝ)^2 + 4*e + 1 := by rw [hP]; ring
  have hkey := key s hs3
  unfold theta ratioBound
  rw [hk1]
  have hkpos : 0 ≤ 1 + (e:ℝ) * L / 2 := by positivity
  calc kappa q e * (1 + (e:ℝ) * L / 2)
      ≤ (P / (1 - 1 / (q:ℝ)) * (q:ℝ) ^ (-(e:ℝ) / 2)) * (1 + (e:ℝ) * L / 2) :=
        mul_le_mul_of_nonneg_right hk hkpos
    _ = (P * A) * ((1:ℝ) / (1 - 1 / (q:ℝ)) * s⁻¹) * (1 + (e:ℝ) * L / 2) := by
        rw [hsplit]; ring
    _ = (P * A) * (s / (s^2 - 1)) * (1 + (e:ℝ) * L / 2) := by rw [hfac]
    _ ≤ (P * A) * (11/10 * ((2 + s) / (s^2 + 1))) * ((e:ℝ) * (1 + L / 2)) := by
        have h0 : 0 ≤ s / (s^2 - 1) := div_nonneg hs0 (by nlinarith)
        have hPA : 0 ≤ P * A := mul_nonneg hP0 hA0
        apply mul_le_mul (mul_le_mul_of_nonneg_left hkey hPA) hlog hkpos
        exact mul_nonneg hPA (by linarith)
    _ = 11 / 10 * (e:ℝ) * ((e:ℝ) ^ 2 + 4 * e + 1) * A *
          ((2 + s) / (s ^ 2 + 1) * (1 + 1 * L / 2)) := by
        rw [hPe]; ring

end Paper60.CMScanWork.RatioEstimate
