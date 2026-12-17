import Paper60.OpusBases.X61.Forms
import Paper60.OpusBases.W2.All
import Paper60.X0Batch.Genera

/-! # The canonical coordinates on the compact curve X₀(61)

No weight-two form on `Γ₀(61)` is free of zeros on `ℍ`, so the coordinates are the `W2` ratios
`rᵢ = xᵢ/x₃ = W2.rho x₃ xᵢ` (`x_j = 2f_j` of `X61.Forms`). They lie in the Riemann–Roch space of
the canonical divisor `poles = W2.canDiv x₃` (effective, of degree `2·4 − 2 = 6`). They are
linearly independent, as are the nine products in `pairs` and the fifteen cubic products in
`triples` (`W2.lift_independence_on`). They satisfy `Q(r) = 0` and `C(r) = 0` for the canonical
quadric and cubic (`W2.HasValOn.eq_zero`: the identities hold wherever `x₃ ≠ 0`), and `r₃ = 1`. -/

namespace Paper60.OpusBases.X61
open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section

abbrev Y := Analytic.Curve H

abbrev L61 := MeromorphicFunction Y

/-- `rᵢ = xᵢ/x₃`. -/
def r (i : Fin 4) : L61 := W2.rho (y 3) (y i)

/-- The canonical divisor `div(x₃ dτ)`. -/
def poles : Divisor ℂ L61 := W2.canDiv (y 3) y3_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg y3_ne

theorem poles_degree : Divisor.degree poles = 6 := by
  rw [poles, W2.degree_canDiv, X0Batch.genus61]
  norm_num

theorem r_mem (i : Fin 4) : r i ∈ riemannRochSpace poles := W2.rho_mem y3_ne (y i)

theorem hasVal_r (i : Fin 4) : W2.HasValOn (y 3) (r i) (fun τ ↦ y i τ / y 3 τ) :=
  W2.HasValOn.rho (y i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on y3_ne Y' sections_independent r (fun τ ↦ y 3 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 9 => r (pairs a).1 * r (pairs a).2) := by
  apply W2.lift_independence_on y3_ne _ products_independent _ (fun τ ↦ y 3 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs a).1).mul (hasVal_r (pairs a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change y (pairs a).1 τ / y 3 τ * (y (pairs a).2 τ / y 3 τ) =
    y (pairs a).1 τ * y (pairs a).2 τ / y 3 τ ^ 2
  ring

theorem cubic_r_independent :
    LinearIndependent ℂ
      (fun a : Fin 15 => r (triples a).1 * r (triples a).2.1 * r (triples a).2.2) := by
  apply W2.lift_independence_on y3_ne _ cubic_independent _ (fun τ ↦ y 3 τ ^ 3)
    (fun _ h ↦ pow_ne_zero 3 h)
  intro a τ hτ
  rw [(((hasVal_r (triples a).1).mul (hasVal_r (triples a).2.1)).mul
    (hasVal_r (triples a).2.2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change y (triples a).1 τ / y 3 τ * (y (triples a).2.1 τ / y 3 τ) *
      (y (triples a).2.2 τ / y 3 τ) =
    y (triples a).1 τ * y (triples a).2.1 τ * y (triples a).2.2 τ / y 3 τ ^ 3
  ring

/-- Splits `HasValOn P ?v`, for `P` a polynomial expression in the `rᵢ`, into its atoms. -/
local macro "hasval" : tactic =>
  `(tactic| repeat' first | with_reducible apply W2.HasValOn.sub |
      with_reducible apply W2.HasValOn.add | with_reducible apply W2.HasValOn.pow |
      with_reducible apply W2.HasValOn.mul | with_reducible apply W2.HasValOn.ofNat |
      with_reducible apply hasVal_r)

/-- **The quadric:** `Q(r) = 0`. -/
theorem r_quad :
    r 1 ^ 2 - r 0 * r 2 + r 1 * r 2 + 2 * r 2 ^ 2 - r 0 * r 3 + r 1 * r 3 - r 2 * r 3 +
      r 3 ^ 2 = 0 := by
  apply W2.HasValOn.eq_zero y3_ne
  · hasval
  · intro τ hτ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_quad τ

/-- **The cubic:** `C(r) = 0`. -/
theorem r_cubic :
    2 * r 1 ^ 3 + 6 * r 1 ^ 2 * r 2 + 5 * r 1 * r 2 ^ 2 + 6 * r 2 ^ 3 - 2 * r 0 ^ 2 * r 3 -
      2 * r 0 * r 1 * r 3 - 4 * r 1 ^ 2 * r 3 + 2 * r 1 * r 2 * r 3 - 10 * r 2 ^ 2 * r 3 +
      4 * r 0 * r 3 ^ 2 - 5 * r 1 * r 3 ^ 2 + 6 * r 2 * r 3 ^ 2 - 4 * r 3 ^ 3 = 0 := by
  apply W2.HasValOn.eq_zero y3_ne
  · hasval
  · intro τ hτ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_cubic τ

/-- `r₃ = 1`. -/
theorem r_three : r 3 = 1 := W2.rho_self y3_ne

end
end Paper60.OpusBases.X61

#print axioms Paper60.OpusBases.X61.r_mem
#print axioms Paper60.OpusBases.X61.r_independent
#print axioms Paper60.OpusBases.X61.products_r_independent
#print axioms Paper60.OpusBases.X61.cubic_r_independent
#print axioms Paper60.OpusBases.X61.r_quad
#print axioms Paper60.OpusBases.X61.r_cubic
#print axioms Paper60.OpusBases.X61.r_three
#print axioms Paper60.OpusBases.X61.poles_degree
#print axioms Paper60.OpusBases.X61.poles_nonneg
