import Paper60.FullScanWork.Analytic
import Paper60.CMScanWork.OddKappa
import Paper60.CMScanWork.DyadicKappa

/-! # Exponent tails at the small primes

For `e ≥ 60`: `θ(2,e) ≤ 23/10^5` (from `DyadicKappa`) and `θ(p,e) ≤ 10^{-8}` for
`p ∈ {3,5,7}` (from `OddKappa`), using that the majorants decrease for `e ≥ 60`. -/

namespace Paper60.FullScanWork.SmallTail

open Paper60.CMScanSpec Paper60.FullScanWork.Analytic Real

theorem rpow_half_eq {q : ℝ} (hq : 0 < q) (e : ℕ) :
    q ^ (-(e:ℝ) / 2) = (1 / Real.sqrt q) ^ e := by
  have e1 : -(e:ℝ) / 2 = -((1/2 : ℝ) * e) := by ring
  rw [e1, Real.rpow_neg hq.le, Real.rpow_mul hq.le, Real.rpow_natCast, ← Real.sqrt_eq_rpow,
    one_div_pow, one_div]

/-- A decreasing majorant `P(e) w^e` stays below its value at `e = 60`. -/
theorem decay {P : ℕ → ℝ} {w : ℝ} (hw : 0 ≤ w) (hP : ∀ e, 0 ≤ P e)
    (hstep : ∀ e, 60 ≤ e → P (e+1) * w ≤ P e) :
    ∀ e, 60 ≤ e → P e * w ^ e ≤ P 60 * w ^ 60 := by
  intro e he
  obtain ⟨k, rfl⟩ : ∃ k, e = 60 + k := ⟨e - 60, by omega⟩
  clear he
  induction k with
  | zero => simp
  | succ k ih =>
    calc P (60 + (k+1)) * w ^ (60 + (k+1)) = (P (60 + k + 1) * w) * w ^ (60 + k) := by
          rw [show 60 + (k+1) = 60 + k + 1 by omega, pow_succ]; ring
      _ ≤ P (60 + k) * w ^ (60 + k) :=
          mul_le_mul_of_nonneg_right (hstep _ (by omega)) (pow_nonneg hw _)
      _ ≤ P 60 * w ^ 60 := ih

theorem theta_two_tail {e : ℕ} (he : 60 ≤ e) : theta 2 e ≤ 23 / 100000 := by
  have hk := CMScanWork.DyadicKappa.result e (by omega)
  rw [rpow_half_eq (by norm_num)] at hk
  set w := 1 / Real.sqrt 2 with hw
  have hw0 : 0 ≤ w := by positivity
  have hs : (1414/1000 : ℝ) ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hw1 : w ≤ 1000/1414 := by
    rw [hw, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hl : Real.log 2 < 1 := by have := Real.log_two_lt_d9; linarith
  have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  set P : ℕ → ℝ := fun e => (((e:ℝ)+1)^2 + 4*e) * (2 + e) with hP
  have hP0 : ∀ e, 0 ≤ P e := fun e => by simp only [hP]; positivity
  have hstep : ∀ e, 60 ≤ e → P (e+1) * w ≤ P e := by
    intro e he
    have he' : (60:ℝ) ≤ e := by exact_mod_cast he
    simp only [hP]; push_cast
    have hpos : 0 ≤ ((((e:ℝ) + 1) + 1) ^ 2 + 4 * ((e:ℝ) + 1)) * (2 + ((e:ℝ) + 1)) := by positivity
    calc ((((e:ℝ) + 1) + 1) ^ 2 + 4 * ((e:ℝ) + 1)) * (2 + ((e:ℝ) + 1)) * w
        ≤ ((((e:ℝ) + 1) + 1) ^ 2 + 4 * ((e:ℝ) + 1)) * (2 + ((e:ℝ) + 1)) * (1000/1414) :=
          mul_le_mul_of_nonneg_left hw1 hpos
      _ ≤ (((e:ℝ) + 1) ^ 2 + 4 * e) * (2 + e) := by nlinarith [sq_nonneg ((e:ℝ) - 60)]
  have hθ : theta 2 e ≤ P e * w ^ e := by
    rw [Analytic.theta_eq]
    have h1 : (1 + (e:ℝ) * Real.log 2 / 2) ≤ 1 + e / 2 := by
      have : (e:ℝ) * Real.log 2 ≤ e * 1 := mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg e)
      linarith
    have h2 : 0 ≤ 1 + (e:ℝ) * Real.log 2 / 2 := by positivity
    calc kappa 2 e * (1 + (e:ℝ) * Real.log 2 / 2)
        ≤ (2 * (((e:ℝ) + 1) ^ 2 + 4 * e) * w ^ e) * (1 + e / 2) :=
          mul_le_mul hk h1 h2 (by positivity)
      _ = P e * w ^ e := by simp only [hP]; ring
  have h60 : P 60 * w ^ 60 ≤ 23 / 100000 := by
    have : w ^ 60 = (1/2) ^ 30 := by
      rw [show (60:ℕ) = 2 * 30 by norm_num, pow_mul, hw, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [this]; simp only [hP]; norm_num
  exact hθ.trans ((decay hw0 hP0 hstep e he).trans h60)

theorem log_le_two {p : ℕ} (hp : p ≤ 7) : Real.log p ≤ 2 := by
  rcases Nat.eq_zero_or_pos p with rfl | hp0
  · simp
  rw [Real.log_le_iff_le_exp (by exact_mod_cast hp0)]
  have h1 : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
  have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
  have : (p:ℝ) ≤ 7 := by exact_mod_cast hp
  nlinarith

theorem theta_odd_tail {p e : ℕ} (hp : p.Prime) (hp3 : 3 ≤ p) (hp7 : p ≤ 7) (he : 60 ≤ e) :
    theta p e ≤ 1 / 100000000 := by
  have hk := CMScanWork.OddKappa.result p e hp (by omega) (by omega)
  have hp0 : (0:ℝ) < p := by exact_mod_cast hp.pos
  have hp3' : (3:ℝ) ≤ p := by exact_mod_cast hp3
  rw [rpow_half_eq hp0] at hk
  set w := 1 / Real.sqrt 3 with hw
  have hw0 : 0 ≤ w := by positivity
  have hs : (1732/1000 : ℝ) ≤ Real.sqrt 3 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]; norm_num
  have hw1 : w ≤ 1000/1732 := by
    rw [hw, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hwp : 1 / Real.sqrt p ≤ w := by
    rw [hw]; apply div_le_div_of_nonneg_left (by norm_num) (by positivity)
    exact Real.sqrt_le_sqrt hp3'
  have hfrac : 1 / (1 - 1 / (p:ℝ)) ≤ 3 / 2 := by
    rw [div_le_div_iff₀ (by rw [sub_pos, div_lt_one hp0]; linarith) (by norm_num)]
    rw [one_div]
    have : (p:ℝ)⁻¹ ≤ 1/3 := by rw [inv_le_comm₀ hp0 (by norm_num)]; linarith
    linarith
  have hl := log_le_two hp7
  set P : ℕ → ℝ := fun e => (((e:ℝ)+1)^2 + 2*e) * (3/2) * (1 + e) with hP
  have hP0 : ∀ e, 0 ≤ P e := fun e => by simp only [hP]; positivity
  have hstep : ∀ e, 60 ≤ e → P (e+1) * w ≤ P e := by
    intro e he
    have he' : (60:ℝ) ≤ e := by exact_mod_cast he
    simp only [hP]; push_cast
    have hpos : 0 ≤ ((((e:ℝ) + 1) + 1) ^ 2 + 2 * ((e:ℝ) + 1)) * (3/2) * (1 + ((e:ℝ) + 1)) := by
      positivity
    calc ((((e:ℝ) + 1) + 1) ^ 2 + 2 * ((e:ℝ) + 1)) * (3/2) * (1 + ((e:ℝ) + 1)) * w
        ≤ ((((e:ℝ) + 1) + 1) ^ 2 + 2 * ((e:ℝ) + 1)) * (3/2) * (1 + ((e:ℝ) + 1)) * (1000/1732) :=
          mul_le_mul_of_nonneg_left hw1 hpos
      _ ≤ (((e:ℝ) + 1) ^ 2 + 2 * e) * (3/2) * (1 + e) := by nlinarith [sq_nonneg ((e:ℝ) - 60)]
  have hθ : theta p e ≤ P e * w ^ e := by
    rw [Analytic.theta_eq]
    have h1 : (1 + (e:ℝ) * Real.log p / 2) ≤ 1 + e := by
      have : (e:ℝ) * Real.log p ≤ e * 2 := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg e)
      linarith
    have h2 : 0 ≤ 1 + (e:ℝ) * Real.log p / 2 := by
      have := Real.log_nonneg (show (1:ℝ) ≤ p by linarith); positivity
    have hpow : (1 / Real.sqrt p) ^ e ≤ w ^ e := pow_le_pow_left₀ (by positivity) hwp e
    have hpoly : 0 ≤ ((e:ℝ) + 1) ^ 2 + 2 * e := by positivity
    have hk' : kappa p e ≤ (((e:ℝ) + 1) ^ 2 + 2 * e) * (3/2) * w ^ e := by
      refine hk.trans ?_
      rw [div_mul_eq_mul_div, mul_div_assoc]
      calc (((e:ℝ) + 1) ^ 2 + 2 * e) * ((1 / Real.sqrt p) ^ e / (1 - 1 / p))
          = (((e:ℝ) + 1) ^ 2 + 2 * e) * ((1 / Real.sqrt p) ^ e * (1 / (1 - 1 / p))) := by ring
        _ ≤ (((e:ℝ) + 1) ^ 2 + 2 * e) * (w ^ e * (3/2)) := by
          apply mul_le_mul_of_nonneg_left _ hpoly
          exact mul_le_mul hpow hfrac (by
            rw [one_div_nonneg, sub_nonneg, div_le_one hp0]; linarith) (by positivity)
        _ = (((e:ℝ) + 1) ^ 2 + 2 * e) * (3/2) * w ^ e := by ring
    calc kappa p e * (1 + (e:ℝ) * Real.log p / 2)
        ≤ ((((e:ℝ) + 1) ^ 2 + 2 * e) * (3/2) * w ^ e) * (1 + e) :=
          mul_le_mul hk' h1 h2 (by positivity)
      _ = P e * w ^ e := by simp only [hP]; ring
  have h60 : P 60 * w ^ 60 ≤ 1 / 100000000 := by
    have : w ^ 60 = (1/3) ^ 30 := by
      rw [show (60:ℕ) = 2 * 30 by norm_num, pow_mul, hw, div_pow, Real.sq_sqrt (by norm_num)]
      norm_num
    rw [this]; simp only [hP]; norm_num
  exact hθ.trans ((decay hw0 hP0 hstep e he).trans h60)

end Paper60.FullScanWork.SmallTail
