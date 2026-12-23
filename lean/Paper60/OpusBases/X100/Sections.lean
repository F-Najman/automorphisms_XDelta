import Paper60.OpusBases.X100.Forms
import Paper60.OpusBases.W2.All
import Paper60.X0Batch.Genera

/-! # The canonical coordinates on the compact curve X₀(100)

The coordinates are the `W2` ratios `rᵢ = zᵢ/z₀ = W2.rho z₀ zᵢ` of the eta quotients of
`X100.Forms`. They lie in the Riemann–Roch space of the canonical divisor `poles = W2.canDiv z₀`
(effective, of degree `2·7 − 2 = 12`). They are linearly independent, as are the eighteen
quadratic monomials `pairs` (`W2.lift_independence_on`). They satisfy the ten quadrics of
`X100.Forms` (`W2.HasValOn.eq_zero`), and `r₀ = 1`. -/

namespace Paper60.OpusBases.X100
open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section

abbrev Y := Analytic.Curve H

abbrev L100 := MeromorphicFunction Y

/-- `rᵢ = zᵢ/z₀`. -/
def r (i : Fin 7) : L100 := W2.rho (y 0) (y i)

/-- The canonical divisor `div(z₀ dτ)`. -/
def poles : Divisor ℂ L100 := W2.canDiv (y 0) y0_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg y0_ne

theorem poles_degree : Divisor.degree poles = 12 := by
  rw [poles, W2.degree_canDiv, X0Batch.genus100]
  norm_num

theorem r_mem (i : Fin 7) : r i ∈ riemannRochSpace poles := W2.rho_mem y0_ne (y i)

theorem hasVal_r (i : Fin 7) : W2.HasValOn (y 0) (r i) (fun τ ↦ y i τ / y 0 τ) :=
  W2.HasValOn.rho (y i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on y0_ne Y' sections_independent r (fun τ ↦ y 0 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2) := by
  apply W2.lift_independence_on y0_ne _ products_independent _ (fun τ ↦ y 0 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs a).1).mul (hasVal_r (pairs a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change y (pairs a).1 τ / y 0 τ * (y (pairs a).2 τ / y 0 τ) =
    y (pairs a).1 τ * y (pairs a).2 τ / y 0 τ ^ 2
  ring

/-- Splits `HasValOn P ?v`, for `P` a polynomial expression in the `rᵢ`, into its atoms. -/
local macro "hasval" : tactic =>
  `(tactic| repeat' first | with_reducible apply W2.HasValOn.sub |
      with_reducible apply W2.HasValOn.add | with_reducible apply W2.HasValOn.pow |
      with_reducible apply W2.HasValOn.mul | with_reducible apply W2.HasValOn.neg |
      with_reducible apply W2.HasValOn.ofNat | with_reducible apply hasVal_r)

theorem r_Q0 : r 1 * r 4 - r 0 ^ 2 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_Q0 τ

theorem r_Q1 : r 2 * r 5 - r 0 ^ 2 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_Q1 τ

theorem r_Q2 : r 3 * r 6 - r 0 ^ 2 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_Q2 τ

theorem r_Q3 : r 1 * r 3 - r 0 * r 2 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination y_Q3 τ

theorem r_Q4 : r 2 * r 4 - r 0 * r 3 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination y_Q4 τ

theorem r_Q5 : r 3 * r 5 - r 0 * r 4 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination y_Q5 τ

theorem r_Q6 : r 4 * r 6 - r 0 * r 5 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination y_Q6 τ

theorem r_Q7 : r 1 * r 5 - r 0 * r 6 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination y_Q7 τ

theorem r_Q8 : r 2 * r 6 - r 0 * r 1 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.sub_apply, Pi.mul_apply]
    field_simp
    linear_combination y_Q8 τ

theorem r_Q9 :
    r 1 * r 2 + 2 * r 0 ^ 2 - 2 * (r 0 * r 1) - 2 * (r 0 * r 2) + 2 * (r 0 * r 3) -
      2 * (r 0 * r 4) - 2 * (r 0 * r 5) + 2 * (r 0 * r 6) - r 2 * r 3 - r 3 * r 4 + r 4 * r 5 -
      r 5 * r 6 - r 1 * r 6 = 0 := by
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_Q9 τ

/-- `r₀ = 1`. -/
theorem r_zero : r 0 = 1 := W2.rho_self y0_ne

end
end Paper60.OpusBases.X100

#print axioms Paper60.OpusBases.X100.r_mem
#print axioms Paper60.OpusBases.X100.poles_degree
#print axioms Paper60.OpusBases.X100.r_independent
#print axioms Paper60.OpusBases.X100.products_r_independent
#print axioms Paper60.OpusBases.X100.r_Q0
#print axioms Paper60.OpusBases.X100.r_Q9
#print axioms Paper60.OpusBases.X100.r_zero
