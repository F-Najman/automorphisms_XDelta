import TauCeti.Combinatorics.Enumerative.Pentagonal.EulerFunction
import TauCeti.NumberTheory.ModularForms.DedekindEta.Quotient
import TauCeti.NumberTheory.ModularForms.DedekindEta.Basic
import TauCeti.NumberTheory.ModularForms.QExpansion.Basic
import TauCeti.RingTheory.MvPowerSeries.Inverse

/-!
# Integral q-expansions of eta quotients

The normalized Euler function has the integral pentagonal Taylor series.
The infinity expansion of an eta quotient is obtained by expanding the
exponents of that series and applying the signed eta exponents.
-/

namespace Paper60

open TauCeti TauCeti.ModularForm Complex PowerSeries Filter
open scoped BigOperators Topology UpperHalfPlane

noncomputable section

/-- An integral Euler factor at (q^d), raised to the signed exponent (r).
Negative exponents use the formal inverse associated to constant term one. -/
def etaEulerFactor (d : ℕ) (r : ℤ) : PowerSeries ℤ :=
  if hd : d = 0 then 1 else
    let P := PowerSeries.expand d hd (pentagonalSeries ℤ)
    if 0 ≤ r then P ^ r.toNat else P.invOfUnit 1 ^ r.natAbs

/-- The expected integral expansion of the eta quotient, including its initial
monomial (X^e). -/
def etaEulerSeries (N : ℕ) (r : ℕ → ℤ) (e : ℕ) : PowerSeries ℤ :=
  PowerSeries.X ^ e * ∏ d ∈ N.divisors, etaEulerFactor d (r d)

private def etaEulerFunction (N : ℕ) (r : ℕ → ℤ) (e : ℕ) : ℂ → ℂ :=
  (fun q : ℂ ↦ q) ^ e * ∏ d ∈ N.divisors, fun q : ℂ ↦ eulerFunction (q ^ d) ^ r d

private theorem etaEulerFunction_apply (N : ℕ) (r : ℕ → ℤ) (e : ℕ) (q : ℂ) :
    etaEulerFunction N r e q = q ^ e * ∏ d ∈ N.divisors, eulerFunction (q ^ d) ^ r d := by
  simp [etaEulerFunction, Finset.prod_fn]

private theorem eulerFunction_negSucc_eq {d : ℕ} (n : ℕ) :
    (fun q : ℂ ↦ eulerFunction (q ^ d) ^ Int.negSucc n) =
      ((fun q : ℂ ↦ eulerFunction (q ^ d))⁻¹) ^ (n + 1) := by
  funext q
  simp only [zpow_negSucc, Pi.pow_apply, Pi.inv_apply, inv_pow]

private theorem analyticAt_etaEulerFactor {d : ℕ} (hd : d ≠ 0) (r : ℤ) :
    AnalyticAt ℂ (fun q : ℂ ↦ eulerFunction (q ^ d) ^ r) 0 := by
  have ha := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) d
  cases r with
  | ofNat n =>
    change AnalyticAt ℂ (fun q : ℂ ↦ eulerFunction (q ^ d) ^ (n : ℤ)) 0
    simpa only [zpow_natCast, ← Pi.pow_def] using ha.pow n
  | negSucc n =>
    have hn : eulerFunction ((0 : ℂ) ^ d) ≠ 0 := by simp [zero_pow hd]
    rw [eulerFunction_negSucc_eq]
    exact (ha.inv hn).pow (n + 1)

private theorem analyticAt_etaEulerFunction (N : ℕ) (r : ℕ → ℤ) (e : ℕ) :
    AnalyticAt ℂ (etaEulerFunction N r e) 0 := by
  unfold etaEulerFunction
  apply AnalyticAt.mul (analyticAt_id.pow e)
  exact Finset.analyticAt_prod _ fun d hd ↦
    analyticAt_etaEulerFactor (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)) _

private theorem eta_eq_exp_mul_euler_scaled {z : UpperHalfPlane}
    {d : ℕ} (hd : d ≠ 0) :
    _root_.ModularForm.eta ((d : ℂ) * z) =
      Complex.exp ((d : ℂ) * (2 * Real.pi * I * z / 24)) *
      eulerFunction ((Function.Periodic.qParam 1 z) ^ d) := by
  have hq : ‖Function.Periodic.qParam 1 z‖ < 1 := by
    exact Function.Periodic.norm_qParam_lt_one zero_lt_one z.im_pos
  have hqd := norm_pow_lt_one hq hd
  rw [eta_eq_exp_mul_tprod, eulerFunction_eq_tprod hqd]
  have hExp : Complex.exp (2 * Real.pi * I * ((d : ℂ) * z)) =
      (Function.Periodic.qParam 1 z) ^ d := by
    simp only [Function.Periodic.qParam, Complex.ofReal_one, div_one]
    rw [← Complex.exp_natCast_mul]
    congr 1
    ring
  rw [hExp]
  congr 2
  ring

private theorem etaQuotient_eq_etaEulerFunction (N : ℕ) (r : ℕ → ℤ) (e : ℕ)
    (he : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (e : ℤ)) (z : UpperHalfPlane) :
    etaQuotient N r z = etaEulerFunction N r e (Function.Periodic.qParam 1 z) := by
  rw [etaQuotient_apply, etaEulerFunction_apply]
  let a : ℂ := 2 * Real.pi * I * z / 24
  let q : ℂ := Function.Periodic.qParam 1 z
  calc
    _ = ∏ d ∈ N.divisors,
      Complex.exp ((((d : ℤ) * r d : ℤ) : ℂ) * a) * eulerFunction (q ^ d) ^ r d := by
        apply Finset.prod_congr rfl
        intro d hd
        rw [eta_eq_exp_mul_euler_scaled (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)),
          mul_zpow, ← Complex.exp_intCast_mul]
        congr 2
        push_cast
        ring
    _ = _ := by
      have hqe : Complex.exp (((24 * (e : ℤ) : ℤ) : ℂ) * a) = q ^ e := by
        dsimp [q, Function.Periodic.qParam]
        rw [← Complex.exp_natCast_mul]
        congr 1
        push_cast
        dsimp [a]
        ring
      rw [Finset.prod_mul_distrib, ← Complex.exp_sum, ← Finset.sum_mul, ← Int.cast_sum, he, hqe]

private theorem taylorSeries_finset_prod {ι : Type*} (s : Finset ι) (f : ι → ℂ → ℂ)
    (hf : ∀ i ∈ s, AnalyticAt ℂ (f i) 0) :
    taylorSeries (∏ i ∈ s, f i) 0 = ∏ i ∈ s, taylorSeries (f i) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Pi.one_def]
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, taylorSeries_mul (hf i (by simp)),
      ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))]
    simpa only [← Finset.prod_fn] using
      Finset.analyticAt_prod s (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private theorem taylorSeries_etaEulerFactor {d : ℕ} (hd : d ≠ 0) (r : ℤ) :
    taylorSeries (fun q : ℂ ↦ eulerFunction (q ^ d) ^ r) 0 =
      (etaEulerFactor d r).map (Int.castRingHom ℂ) := by
  have ha := analyticAt_eulerFunction_comp_pow (𝕜 := ℂ) d
  have hn : eulerFunction ((0 : ℂ) ^ d) ≠ 0 := by simp [zero_pow hd]
  cases r with
  | ofNat n =>
    simp [etaEulerFactor, hd, taylorSeries_pow ha, taylorSeries_eulerFunction_comp_pow,
      map_expand, map_pentagonalSeries, ← Pi.pow_def]
  | negSucc n =>
    rw [eulerFunction_negSucc_eq, taylorSeries_pow (ha.inv hn), taylorSeries_inv ha hn,
      taylorSeries_eulerFunction_comp_pow d hd]
    simp [etaEulerFactor, hd, map_invOfUnit_ringHom, map_expand, map_pentagonalSeries]

/-- At width one, the full analytic q-expansion is the integral Euler series
mapped to complex coefficients. The hypothesis gives the nonnegative integral
initial exponent directly from the signed exponent vector. -/
theorem qExpansion_etaQuotient_eq_etaEulerSeries
    (N : ℕ) (r : ℕ → ℤ) (e : ℕ)
    (he : ∑ d ∈ N.divisors, (d : ℤ) * r d = 24 * (e : ℤ)) :
    UpperHalfPlane.qExpansion 1 (fun z : UpperHalfPlane ↦ etaQuotient N r z) =
      (etaEulerSeries N r e).map (Int.castRingHom ℂ) := by
  have ha := analyticAt_etaEulerFunction N r e
  have hc : UpperHalfPlane.cuspFunction 1 (fun z : UpperHalfPlane ↦ etaQuotient N r z) =ᶠ[𝓝 0]
      etaEulerFunction N r e := by
    have hfun := funext (etaQuotient_eq_etaEulerFunction N r e he)
    rw [hfun]
    exact TauCeti.UpperHalfPlane.cuspFunction_comp_qParam_eventuallyEq zero_lt_one ha.continuousAt
  rw [TauCeti.UpperHalfPlane.qExpansion_eq_taylorSeries (ha.congr hc.symm), taylorSeries_congr hc]
  have hp : AnalyticAt ℂ
      (∏ d ∈ N.divisors, fun q : ℂ ↦ eulerFunction (q ^ d) ^ r d) 0 := by
    simpa only [← Finset.prod_fn] using
      Finset.analyticAt_prod N.divisors (fun d hd ↦
        analyticAt_etaEulerFactor (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)) (r d))
  change taylorSeries ((fun q : ℂ ↦ q) ^ e *
    (∏ d ∈ N.divisors, fun q : ℂ ↦ eulerFunction (q ^ d) ^ r d)) 0 = _
  have hId : AnalyticAt ℂ (fun q : ℂ ↦ q) 0 := analyticAt_id
  rw [taylorSeries_mul (hId.pow e) hp, taylorSeries_pow hId,
    taylorSeries_id, taylorSeries_finset_prod _ _ (fun d hd ↦
      analyticAt_etaEulerFactor (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)) (r d))]
  simp only [etaEulerSeries, map_mul, map_pow, map_X, map_prod]
  congr 1
  exact Finset.prod_congr rfl fun d hd ↦
    taylorSeries_etaEulerFactor (Nat.ne_zero_of_lt (Nat.pos_of_mem_divisors hd)) (r d)

end

end Paper60
