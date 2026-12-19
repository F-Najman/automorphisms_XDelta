import Paper60.OpusBases.T1R12.Forms
import Paper60.OpusBases.W2.All

/-! # The canonical coordinates on the compact curve `X_Δ(36)` (Table 1, row 12)

The coordinates are the `W2` ratios `rᵢ = zᵢ/z₀ = W2.rho z₀ zᵢ` of the toric cusp forms of
`T1R12.Forms`. They lie in the Riemann–Roch space of the canonical divisor `poles = W2.canDiv z₀`
(effective, of degree `2·7 − 2 = 12`). They are linearly independent, as are the eighteen
quadratic monomials `pairs` (`W2.lift_independence_on`). They satisfy the nine binomials and the
curve quadric (`W2.HasValOn.eq_zero`), and `r₀ = 1`. -/

namespace Paper60.OpusBases.T1R12
open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open Paper60.L21 (ω)
open scoped UpperHalfPlane
noncomputable section

abbrev Y := Analytic.Curve H

abbrev L := MeromorphicFunction Y

/-- `rᵢ = zᵢ/z₀`. -/
def r (i : Fin 7) : L := W2.rho (z 0) (z i)

/-- The canonical divisor `div(z₀ dτ)`. -/
def poles : Divisor ℂ L := W2.canDiv (z 0) z0_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg z0_ne

theorem poles_degree : Divisor.degree poles = 12 := by
  rw [poles, W2.degree_canDiv, OpusFour.Table1Mask.T1Row12.genus_H]
  norm_num

theorem r_mem (i : Fin 7) : r i ∈ riemannRochSpace poles := W2.rho_mem z0_ne (z i)

theorem hasVal_r (i : Fin 7) : W2.HasValOn (z 0) (r i) (fun τ ↦ z i τ / z 0 τ) :=
  W2.HasValOn.rho (z i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on z0_ne Y' sections_independent r (fun τ ↦ z 0 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2) := by
  apply W2.lift_independence_on z0_ne _ products_independent _ (fun τ ↦ z 0 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs a).1).mul (hasVal_r (pairs a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change z (pairs a).1 τ / z 0 τ * (z (pairs a).2 τ / z 0 τ) =
    z (pairs a).1 τ * z (pairs a).2 τ / z 0 τ ^ 2
  ring

/-- Splits `HasValOn P ?v`, for `P` a polynomial expression in the `rᵢ`, into its atoms. -/
local macro "hasval" : tactic =>
  `(tactic| repeat' first | with_reducible apply W2.HasValOn.sub |
      with_reducible apply W2.HasValOn.add | with_reducible apply W2.HasValOn.pow |
      with_reducible apply W2.HasValOn.mul | with_reducible apply W2.HasValOn.neg |
      with_reducible apply W2.HasValOn.const | with_reducible apply hasVal_r)

/-- A binomial `r_a r_b = r_c r_d` from `z_a z_b = z_c z_d`. -/
theorem r_binom (a b c d : Fin 7) (h : ∀ τ, z a τ * z b τ = z c τ * z d τ) :
    r a * r b - r c * r d = 0 := by
  apply W2.HasValOn.eq_zero z0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination h τ

theorem r_Q0 : r 1 * r 4 - r 0 * r 0 = 0 := r_binom 1 4 0 0 z_Q0
theorem r_Q1 : r 2 * r 5 - r 0 * r 0 = 0 := r_binom 2 5 0 0 z_Q1
theorem r_Q2 : r 3 * r 6 - r 0 * r 0 = 0 := r_binom 3 6 0 0 z_Q2
theorem r_Q3 : r 1 * r 3 - r 0 * r 2 = 0 := r_binom 1 3 0 2 z_Q3
theorem r_Q4 : r 2 * r 4 - r 0 * r 3 = 0 := r_binom 2 4 0 3 z_Q4
theorem r_Q5 : r 3 * r 5 - r 0 * r 4 = 0 := r_binom 3 5 0 4 z_Q5
theorem r_Q6 : r 4 * r 6 - r 0 * r 5 = 0 := r_binom 4 6 0 5 z_Q6
theorem r_Q7 : r 1 * r 5 - r 0 * r 6 = 0 := r_binom 1 5 0 6 z_Q7
theorem r_Q8 : r 2 * r 6 - r 0 * r 1 = 0 := r_binom 2 6 0 1 z_Q8

/-- **The curve quadric** `r₁r₂ + ω r₂r₃ + ω r₃r₄ + r₄r₅ + ω² r₅r₆ + ω² r₆r₁ = 0`. -/
theorem r_Q9 :
    r 1 * r 2 + algebraMap ℂ L ω * (r 2 * r 3) + algebraMap ℂ L ω * (r 3 * r 4) + r 4 * r 5 +
      algebraMap ℂ L (-1 - ω) * (r 5 * r 6) + algebraMap ℂ L (-1 - ω) * (r 6 * r 1) = 0 := by
  apply W2.HasValOn.eq_zero z0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.add_apply, Pi.mul_apply]
    field_simp
    linear_combination z_Q9 τ

/-- `r₀ = 1`. -/
theorem r_zero : r 0 = 1 := W2.rho_self z0_ne

end
end Paper60.OpusBases.T1R12

#print axioms Paper60.OpusBases.T1R12.r_mem
#print axioms Paper60.OpusBases.T1R12.poles_degree
#print axioms Paper60.OpusBases.T1R12.r_independent
#print axioms Paper60.OpusBases.T1R12.products_r_independent
#print axioms Paper60.OpusBases.T1R12.r_Q0
#print axioms Paper60.OpusBases.T1R12.r_Q9
#print axioms Paper60.OpusBases.T1R12.r_zero
