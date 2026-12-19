import Paper60.OpusBases.T1R5.Forms
import Paper60.OpusBases.W2.All

/-! # The canonical coordinates on the compact curve `X_Δ(26)` (Table 1, row 5)

The coordinates are the `W2` ratios `rᵢ = xᵢ/x₃ = W2.rho x₃ xᵢ` of the cusp forms of
`T1R5.Forms`. They lie in the Riemann–Roch space of the canonical divisor `poles = W2.canDiv x₃`
(effective, of degree `2·4 − 2 = 6`). They are linearly independent, as are the nine products in
`pairs` and the fifteen cubic products in `triples` (`W2.lift_independence_on`). They satisfy the
canonical quadric and cubic (`W2.HasValOn.eq_zero`: the identities hold wherever `x₃ ≠ 0`), and
`r₃ = 1`. -/

namespace Paper60.OpusBases.T1R5
open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section

abbrev Y := Analytic.Curve H

abbrev L := MeromorphicFunction Y

/-- `rᵢ = xᵢ/x₃`. -/
def r (i : Fin 4) : L := W2.rho (x 3) (x i)

/-- The canonical divisor `div(x₃ dτ)`. -/
def poles : Divisor ℂ L := W2.canDiv (x 3) x3_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg x3_ne

theorem poles_degree : Divisor.degree poles = 6 := by
  rw [poles, W2.degree_canDiv, OpusFour.Table1Mask.T1Row5.genus_H]
  norm_num

theorem r_mem (i : Fin 4) : r i ∈ riemannRochSpace poles := W2.rho_mem x3_ne (x i)

theorem hasVal_r (i : Fin 4) : W2.HasValOn (x 3) (r i) (fun τ ↦ x i τ / x 3 τ) :=
  W2.HasValOn.rho (x i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on x3_ne Y' sections_independent r (fun τ ↦ x 3 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 9 => r (pairs a).1 * r (pairs a).2) := by
  apply W2.lift_independence_on x3_ne _ products_independent _ (fun τ ↦ x 3 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs a).1).mul (hasVal_r (pairs a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change x (pairs a).1 τ / x 3 τ * (x (pairs a).2 τ / x 3 τ) =
    x (pairs a).1 τ * x (pairs a).2 τ / x 3 τ ^ 2
  ring

theorem cubic_r_independent :
    LinearIndependent ℂ
      (fun a : Fin 15 => r (triples a).1 * r (triples a).2.1 * r (triples a).2.2) := by
  apply W2.lift_independence_on x3_ne _ cubic_independent _ (fun τ ↦ x 3 τ ^ 3)
    (fun _ h ↦ pow_ne_zero 3 h)
  intro a τ hτ
  rw [(((hasVal_r (triples a).1).mul (hasVal_r (triples a).2.1)).mul
    (hasVal_r (triples a).2.2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change x (triples a).1 τ / x 3 τ * (x (triples a).2.1 τ / x 3 τ) *
      (x (triples a).2.2 τ / x 3 τ) =
    x (triples a).1 τ * x (triples a).2.1 τ * x (triples a).2.2 τ / x 3 τ ^ 3
  ring

/-- Splits `HasValOn P ?v`, for `P` a polynomial expression in the `rᵢ`, into its atoms. -/
local macro "hasval" : tactic =>
  `(tactic| repeat' first | with_reducible apply W2.HasValOn.sub |
      with_reducible apply W2.HasValOn.add | with_reducible apply W2.HasValOn.pow |
      with_reducible apply W2.HasValOn.mul | with_reducible apply W2.HasValOn.ofNat |
      with_reducible apply W2.HasValOn.neg |
      with_reducible apply hasVal_r)

/-- **The quadric:** `r₂² + 3r₃² = 4(r₀² − r₀r₁ + r₁²)`. -/
theorem r_quad : -4 * r 0 ^ 2 + 4 * r 0 * r 1 - 4 * r 1 ^ 2 + r 2 ^ 2 + 3 * r 3 ^ 2 = 0 := by
  apply W2.HasValOn.eq_zero x3_ne
  · hasval
  · intro τ hτ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
    field_simp
    linear_combination x_quad τ

/-- **The cubic:** `C(r) = 0`. -/
theorem r_cubic :
    10 * r 0 ^ 3 + 12 * r 0 ^ 2 * r 1 + 3 * r 0 ^ 2 * r 2 + r 0 ^ 2 * r 3 + 12 * r 0 * r 1 ^ 2 -
      3 * r 0 * r 1 * r 2 - r 0 * r 1 * r 3 + 10 * r 1 ^ 3 + 3 * r 1 ^ 2 * r 2 + r 1 ^ 2 * r 3 -
      2 * r 2 ^ 3 - 7 * r 2 ^ 2 * r 3 + 9 * r 2 * r 3 ^ 2 + 6 * r 3 ^ 3 = 0 := by
  apply W2.HasValOn.eq_zero x3_ne
  · hasval
  · intro τ hτ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination x_cubic τ

/-- `r₃ = 1`. -/
theorem r_three : r 3 = 1 := W2.rho_self x3_ne

end
end Paper60.OpusBases.T1R5

#print axioms Paper60.OpusBases.T1R5.r_mem
#print axioms Paper60.OpusBases.T1R5.r_independent
#print axioms Paper60.OpusBases.T1R5.products_r_independent
#print axioms Paper60.OpusBases.T1R5.cubic_r_independent
#print axioms Paper60.OpusBases.T1R5.r_quad
#print axioms Paper60.OpusBases.T1R5.r_cubic
#print axioms Paper60.OpusBases.T1R5.r_three
#print axioms Paper60.OpusBases.T1R5.poles_degree
#print axioms Paper60.OpusBases.T1R5.poles_nonneg
