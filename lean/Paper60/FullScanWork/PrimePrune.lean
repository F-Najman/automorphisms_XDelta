import Paper60.FullScanTargets
import Paper60.FullScanWork.Analytic

/-! # Stage `PrimePrune`: monotonicity of the DFS in a fresh prime

For a fresh prime `q ≥ 11` the exponent-one value is
`G(n q) = (24/π)(log n + 2 + log q)·K(n)·(2+√q)/(q+1) + (7 A(n) + 6 B(n))·2/(q+1)`
(`cusps(q,1) = 2`, `ψ(q) = q+1`, `κ(q,1) = (2+√q)/(q+1)`).
Both genus correction terms decrease in `q`, and `(Λ + log q)(2+√q)/(q+1)` decreases in `q`
for `Λ ≥ 2`, `q ≥ 4` (`fresh_mono`). -/

namespace Paper60.FullScanWork.PrimePrune

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Analytic Real

/-- `(Λ + log r)(2+√r)/(r+1) ≤ (Λ + log q)(2+√q)/(q+1)` for `4 ≤ q ≤ r`, `Λ ≥ 2`. -/
theorem fresh_mono {Λ q r : ℝ} (hΛ : 2 ≤ Λ) (hq : 4 ≤ q) (hqr : q ≤ r) :
    (Λ + Real.log r) * (2 + Real.sqrt r) / (r + 1) ≤
      (Λ + Real.log q) * (2 + Real.sqrt q) / (q + 1) := by
  set a := Real.sqrt q with ha
  set b := Real.sqrt r with hb
  have ha2 : 2 ≤ a := by
    rw [ha, Real.le_sqrt (by norm_num) (by linarith)]; linarith
  have hab : a ≤ b := Real.sqrt_le_sqrt hqr
  have hqa : q = a * a := (Real.mul_self_sqrt (by linarith)).symm
  have hrb : r = b * b := (Real.mul_self_sqrt (by linarith)).symm
  have ha0 : 0 < a := by linarith
  have hb0 : 0 < b := by linarith
  have hlogq : Real.log q = 2 * Real.log a := by
    rw [hqa, Real.log_mul ha0.ne' ha0.ne']; ring
  have hlogr : Real.log r = 2 * Real.log b := by
    rw [hrb, Real.log_mul hb0.ne' hb0.ne']; ring
  have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
  have hlb : Real.log b * a ≤ Real.log a * a + (b - a) := by
    have h : Real.log (b / a) ≤ b / a - 1 := Real.log_le_sub_one_of_pos (by positivity)
    rw [Real.log_div hb0.ne' ha0.ne'] at h
    have h2 : (Real.log b - Real.log a) * a ≤ (b / a - 1) * a :=
      mul_le_mul_of_nonneg_right h ha0.le
    have h3 : (b / a - 1) * a = b - a := by field_simp
    nlinarith
  set X := Λ + 2 * Real.log b with hX
  set L := Λ + 2 * Real.log a with hL
  have hL2 : 2 ≤ L := by rw [hL]; linarith
  have hXa : X * a ≤ L * a + 2 * (b - a) := by rw [hX, hL]; nlinarith
  rw [hlogq, hlogr, hqa, hrb, div_le_div_iff₀ (by positivity) (by positivity)]
  -- multiply through by a > 0
  have hP : 0 < (2 + b) * (a * a + 1) := by positivity
  have s1 : X * a * ((2 + b) * (a * a + 1)) ≤ (L * a + 2 * (b - a)) * ((2 + b) * (a * a + 1)) :=
    mul_le_mul_of_nonneg_right hXa hP.le
  have inner : 0 ≤ L * a * (2 * a + 2 * b + a * b - 1) - 2 * (2 + b) * (a * a + 1) := by
    have h1 : 0 ≤ (L - 2) * (a * (2 * a + 2 * b + a * b - 1)) := by
      apply mul_nonneg (by linarith); apply mul_nonneg ha0.le; nlinarith
    have h2 : 0 ≤ 2 * a * (2 * a + 2 * b + a * b - 1) - 2 * (2 + b) * (a * a + 1) := by
      nlinarith [mul_nonneg (sub_nonneg.mpr hab) (by linarith : (0:ℝ) ≤ 2 * a - 1)]
    nlinarith
  have s2 : (L * a + 2 * (b - a)) * ((2 + b) * (a * a + 1)) ≤
      L * a * ((2 + a) * (b * b + 1)) := by
    have : L * a * ((2 + a) * (b * b + 1)) - (L * a + 2 * (b - a)) * ((2 + b) * (a * a + 1)) =
        (b - a) * (L * a * (2 * a + 2 * b + a * b - 1) - 2 * (2 + b) * (a * a + 1)) := by ring
    nlinarith [mul_nonneg (sub_nonneg.mpr hab) inner]
  have s3 : X * (2 + b) * (a * a + 1) * a ≤ L * (2 + a) * (b * b + 1) * a := by nlinarith
  exact le_of_mul_le_mul_right s3 ha0

/-- Exponent-one formula for a fresh prime `q ≥ 11`. -/
theorem G_fresh {n q : ℕ} (hn : 0 < n) (hq : q.Prime) (h11 : 11 ≤ q) (hqn : ¬ q ∣ n) :
    G (n * q) = cG * PF κf n * ((Real.log n + 2 + Real.log q) * (2 + Real.sqrt q) / (q + 1)) +
      (7 * PF αf n + 6 * PF βf n) * (2 / ((q:ℝ) + 1)) := by
  have h := G_mul_pow hn hq hqn one_ne_zero
  rw [pow_one] at h
  rw [h, kappa_one hq h11, αf_one, βf_one hq]
  push_cast
  ring

theorem result : Goal.PrimePrune := by
  intro n q r hn hq hr hq11 hqr hqn hrn
  rw [G_fresh hn hr (le_trans hq11 hqr) hrn, G_fresh hn hq hq11 hqn]
  have hK := PFκ_nonneg n
  have hA := PFα_nonneg n
  have hB := PFβ_nonneg n
  have hc := cG_pos
  have hΛ := log_nat_nonneg n
  have hqr' : (q:ℝ) ≤ r := by exact_mod_cast hqr
  have hq4 : (4:ℝ) ≤ q := by exact_mod_cast (show 4 ≤ q by omega)
  have hmono := fresh_mono (Λ := Real.log n + 2) (by linarith) hq4 hqr'
  have hfrac : 2 / ((r:ℝ) + 1) ≤ 2 / ((q:ℝ) + 1) :=
    div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
  have t1 := mul_le_mul_of_nonneg_left hmono (mul_nonneg hc.le hK)
  have t2 := mul_le_mul_of_nonneg_left hfrac (by positivity : 0 ≤ 7 * PF αf n + 6 * PF βf n)
  linarith

end Paper60.FullScanWork.PrimePrune
