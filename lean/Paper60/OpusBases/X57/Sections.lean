import Paper60.OpusBases.X57.Forms
import Paper60.OpusBases.X57.Net
import Paper60.OpusBases.W2.All
import Paper60.X0Batch.Genera

/-! # The canonical coordinates on the compact curve X₀(57)

The forms `y₀, …, y₄` of `X57.Forms` vanish somewhere on `ℍ`, so the coordinates are the `W2`
ratios `rᵢ = yᵢ/y₀ = W2.rho y₀ yᵢ`. They lie in the Riemann–Roch space of the canonical divisor
`poles = W2.canDiv y₀` (effective, of degree `2·5 − 2 = 8`). They are linearly independent, as are
the twelve quadratic monomials `pairs12` (`W2.lift_independence_on`). They satisfy the three
quadrics of `X57.Net` (`W2.HasValOn.eq_zero`: the identities hold wherever `y₀ ≠ 0`), and
`r₀ = 1`. -/

namespace Paper60.OpusBases.X57
open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section

abbrev Y := Analytic.Curve H

abbrev L57 := MeromorphicFunction Y

/-- `rᵢ = yᵢ/y₀`. -/
def r (i : Fin 5) : L57 := W2.rho (y 0) (y i)

/-- The canonical divisor `div(y₀ dτ)`. -/
def poles : Divisor ℂ L57 := W2.canDiv (y 0) y0_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg y0_ne

theorem poles_degree : Divisor.degree poles = 8 := by
  rw [poles, W2.degree_canDiv, X0Batch.genus57]
  norm_num

theorem r_mem (i : Fin 5) : r i ∈ riemannRochSpace poles := W2.rho_mem y0_ne (y i)

theorem hasVal_r (i : Fin 5) : W2.HasValOn (y 0) (r i) (fun τ ↦ y i τ / y 0 τ) :=
  W2.HasValOn.rho (y i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on y0_ne Y' sections_independent r (fun τ ↦ y 0 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 12 => r (pairs12 a).1 * r (pairs12 a).2) := by
  have hp (a : Fin 12) : pairs12 a = pairs (sel a) := by fin_cases a <;> rfl
  apply W2.lift_independence_on y0_ne _ products_independent _ (fun τ ↦ y 0 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs12 a).1).mul (hasVal_r (pairs12 a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change y (pairs12 a).1 τ / y 0 τ * (y (pairs12 a).2 τ / y 0 τ) =
    y (pairs (sel a)).1 τ * y (pairs (sel a)).2 τ / y 0 τ ^ 2
  rw [hp]
  ring

/-- Splits `HasValOn P ?v`, for `P` a polynomial expression in the `rᵢ`, into its atoms. -/
local macro "hasval" : tactic =>
  `(tactic| repeat' first | with_reducible apply W2.HasValOn.sub |
      with_reducible apply W2.HasValOn.add | with_reducible apply W2.HasValOn.pow |
      with_reducible apply W2.HasValOn.mul | with_reducible apply W2.HasValOn.neg |
      with_reducible apply W2.HasValOn.ofNat | with_reducible apply hasVal_r)

/-- **The three quadrics** hold for the coordinates. -/
theorem r_quadrics : quadrics r := by
  refine ⟨?_, ?_, ?_⟩
  · apply W2.HasValOn.eq_zero y0_ne
    · hasval
    · intro τ hτ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      field_simp
      linear_combination y_rel₁ τ
  · apply W2.HasValOn.eq_zero y0_ne
    · hasval
    · intro τ hτ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply]
      field_simp
      linear_combination y_rel₂ τ
  · apply W2.HasValOn.eq_zero y0_ne
    · hasval
    · intro τ hτ
      simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
      field_simp
      linear_combination y_rel₃ τ

/-- `r₀ = 1`. -/
theorem r_zero : r 0 = 1 := W2.rho_self y0_ne

end
end Paper60.OpusBases.X57

#print axioms Paper60.OpusBases.X57.r_mem
#print axioms Paper60.OpusBases.X57.r_independent
#print axioms Paper60.OpusBases.X57.products_r_independent
#print axioms Paper60.OpusBases.X57.r_quadrics
#print axioms Paper60.OpusBases.X57.r_zero
#print axioms Paper60.OpusBases.X57.poles_degree
#print axioms Paper60.OpusBases.X57.poles_nonneg
