import Paper60.OpenAILevel16Work.QuinticIdentityJets
import TauCeti.NumberTheory.ModularForms.SiegelFunction.Basic
import TauCeti.Algebra.BigOperators.ZPow

/-! The exact Euler product on the width-one cusp chart. -/

open Complex Filter
open UpperHalfPlane hiding I
open scoped Real Topology

noncomputable section

namespace Paper60.OpenAILevel16Work.QuinticIdentity

/-- The parameter `q = exp(2πiτ)` at the cusp infinity. -/
def nome (τ : ℍ) : ℂ := Complex.exp (2 * π * I * (τ : ℂ))

theorem nome_tendsto_zero : Tendsto nome atImInfty (𝓝 0) := by
  unfold nome
  simpa only [ofReal_one, one_mul, ofReal_zero, add_zero] using
    TauCeti.UpperHalfPlane.tendsto_exp_two_pi_I_mul_add (x := 1) zero_lt_one 0

private theorem tprod_shift (q : ℂ) (hq : ‖q‖ < 1) (hq₀ : q ≠ 0)
    (j : ℕ) (hj : j ≤ 16) :
    (∏' n : ℕ, (1 - (q ^ 16) ^ (n + 1) * (q ^ j)⁻¹)) =
      (1 - q ^ (16 - j)) * eulerTail (16 - j) q := by
  have hc : q ^ 16 * (q ^ j)⁻¹ = q ^ (16 - j) := by
    calc
      q ^ 16 * (q ^ j)⁻¹ = (q ^ (16 - j) * q ^ j) * (q ^ j)⁻¹ := by
        rw [← pow_add, Nat.sub_add_cancel hj]
      _ = q ^ (16 - j) := by rw [mul_assoc, mul_inv_cancel₀ (pow_ne_zero j hq₀), mul_one]
  have hsmall : ‖q ^ 16‖ < 1 := by
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg q) hq (by decide : (16 : ℕ) ≠ 0)
  have h := TauCeti.tprod_one_sub_pow_mul_eq hsmall ((q ^ j)⁻¹)
  rw [hc] at h
  exact h

/-- In the variable `q = exp(2πiτ)`, the Siegel function at `16τ` splits into its phase and
its two leading Euler factors followed by the two shifted tails. -/
theorem siegelFunction_eq_eulerFactors (τ : ℍ) (j : ℕ) (hj : j ≤ 16) :
    TauCeti.ModularForm.siegelFunction ![(j : ℝ) / 16, 0] (16 * (τ : ℂ)) =
      -Complex.exp (π * I * (bernoulliFun 2 ((j : ℝ) / 16) : ℂ) * (16 * (τ : ℂ))) *
        eulerFactors j (nome τ) := by
  have hτ : 0 < (16 * (τ : ℂ)).im := by
    have h : (0 : ℝ) < 16 * (τ : ℂ).im := mul_pos (by norm_num) τ.im_pos
    simpa [Complex.mul_im] using h
  have hq₀ : nome τ ≠ 0 := Complex.exp_ne_zero _
  have hq : ‖nome τ‖ < 1 := by
    exact UpperHalfPlane.norm_exp_two_pi_I_lt_one τ
  have hq16 : Complex.exp (2 * π * I * (16 * (τ : ℂ))) = nome τ ^ 16 := by
    unfold nome
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  have hqj : Complex.exp (2 * π * I * ((((j : ℝ) / 16 : ℝ) : ℂ) * (16 * (τ : ℂ)))) =
      nome τ ^ j := by
    unfold nome
    rw [← Complex.exp_natCast_mul]
    congr 1
    push_cast
    ring
  rw [TauCeti.ModularForm.siegelFunction_eq_mul_tprod_mul_tprod _ hτ]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ofReal_zero, mul_zero, zero_mul,
    Complex.exp_zero, add_zero, mul_one, hq16, hqj, Complex.exp_neg]
  rw [tprod_shift _ hq hq₀ _ hj]
  unfold eulerFactors leadingFactors eulerTail
  ring

/-- The product of the Euler factors with the given Siegel exponents. -/
def eulerProduct (e : Fin 8 → ℤ) (q : ℂ) : ℂ :=
  ∏ i : Fin 8, eulerFactors (i.val + 1) q ^ e i

/-- The signs and phases cancel when their exponent sums vanish. -/
theorem siegel_product_eq_eulerProduct (e : Fin 8 → ℤ) (τ : ℍ)
    (hs : ∑ i : Fin 8, e i = 0)
    (hb : ∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / 16) = 0) :
    (∏ i : Fin 8, TauCeti.ModularForm.siegelFunction
      ![(((i.val + 1 : ℕ) : ℝ) / 16), 0] (16 * (τ : ℂ)) ^ e i) =
      eulerProduct e (nome τ) := by
  have hterm (i : Fin 8) : TauCeti.ModularForm.siegelFunction
      ![(((i.val + 1 : ℕ) : ℝ) / 16), 0] (16 * (τ : ℂ)) =
      ((-1 : ℂ) * Complex.exp (π * I *
        (bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / 16) : ℂ) * (16 * (τ : ℂ)))) *
        eulerFactors (i.val + 1) (nome τ) := by
    simpa only [neg_one_mul] using siegelFunction_eq_eulerFactors τ (i.val + 1) (by omega)
  simp_rw [hterm, mul_zpow, Finset.prod_mul_distrib]
  rw [Finset.prod_zpow_eq_zpow_sum_of_isUnit _ (by simp : IsUnit (-1 : ℂ)), hs, zpow_zero, one_mul]
  simp only [← Complex.exp_intCast_mul, ← Complex.exp_sum]
  have he : (∑ i : Fin 8, (e i : ℂ) *
      (π * I * (bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / 16) : ℂ) * (16 * (τ : ℂ)))) =
      (π * I * (16 * (τ : ℂ))) *
        ((∑ i : Fin 8, (e i : ℝ) * bernoulliFun 2 (((i.val + 1 : ℕ) : ℝ) / 16) : ℝ) : ℂ) := by
    push_cast
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring
  rw [he, hb, ofReal_zero, mul_zero, Complex.exp_zero, one_mul, eulerProduct]

end Paper60.OpenAILevel16Work.QuinticIdentity
