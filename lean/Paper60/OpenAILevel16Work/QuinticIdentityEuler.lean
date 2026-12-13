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

theorem nome_tendsto_zero : Tendsto nome atImInfty (𝓝 0) :=
  Paper60.IndependentWork.EulerProductAtCusp.nome_tendsto_zero

theorem siegelFunction_eq_eulerFactors (τ : ℍ) (j : ℕ) (hj : j ≤ 16) :
    TauCeti.ModularForm.siegelFunction ![(j : ℝ) / 16, 0] (16 * (τ : ℂ)) =
      -Complex.exp (π * I * (bernoulliFun 2 ((j : ℝ) / 16) : ℂ) * (16 * (τ : ℂ))) *
        eulerFactors j (nome τ) := by
  simpa only [Nat.cast_ofNat, nome, IndependentWork.EulerProductAtCusp.nome] using
    Paper60.IndependentWork.EulerProductAtCusp.siegelFunction_eq_eulerFactors
      (N := 16) (by decide) τ j hj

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
