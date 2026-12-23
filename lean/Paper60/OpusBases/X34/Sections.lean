import Paper60.OpusBases.X34.Forms
import Paper60.OpusBases.X34.QuarticCert
import Paper60.OpusBases.W2.All
import Paper60.X0Batch.Genera

/-! # The canonical coordinates on the compact curve X₀(34)

The forms `y₀, y₁, y₂` of `X34.Forms` vanish somewhere on `ℍ`, so the coordinates are the `W2`
ratios `rᵢ = yᵢ/y₀ = W2.rho y₀ yᵢ`. They lie in the Riemann–Roch space of the canonical divisor
`poles = W2.canDiv y₀` (effective, of degree `2·3 − 2 = 4`). They are linearly independent, as are
the six quadratic monomials in `pairs` and the fourteen quartic monomials other than `r₂⁴`
(`W2.lift_independence_on`). They satisfy the plane quartic `F(r₀, r₁, r₂) = 0`
(`W2.HasValOn.eq_zero`: the identity holds wherever `y₀ ≠ 0`), and `r₀ = 1`. -/

namespace Paper60.OpusBases.X34
open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section

abbrev Y := Analytic.Curve H

abbrev L34 := MeromorphicFunction Y

/-- `rᵢ = yᵢ/y₀`. -/
def r (i : Fin 3) : L34 := W2.rho (y 0) (y i)

/-- The canonical divisor `div(y₀ dτ)`. -/
def poles : Divisor ℂ L34 := W2.canDiv (y 0) y0_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg y0_ne

theorem poles_degree : Divisor.degree poles = 4 := by
  rw [poles, W2.degree_canDiv, X0Batch.genus34]
  norm_num

theorem r_mem (i : Fin 3) : r i ∈ riemannRochSpace poles := W2.rho_mem y0_ne (y i)

theorem hasVal_r (i : Fin 3) : W2.HasValOn (y 0) (r i) (fun τ ↦ y i τ / y 0 τ) :=
  W2.HasValOn.rho (y i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on y0_ne Y' sections_independent r (fun τ ↦ y 0 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 6 => r (pairs a).1 * r (pairs a).2) := by
  apply W2.lift_independence_on y0_ne _ products_independent _ (fun τ ↦ y 0 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs a).1).mul (hasVal_r (pairs a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change y (pairs a).1 τ / y 0 τ * (y (pairs a).2 τ / y 0 τ) =
    y (pairs a).1 τ * y (pairs a).2 τ / y 0 τ ^ 2
  ring

/-- The quartic monomial `r₀ᵃ r₁ᵇ r₂ᶜ` with exponents `quartExp m = (a, b, c)`. -/
def quarticMonomial (m : Fin 15) : L34 :=
  r 0 ^ (quartExp m).1 * r 1 ^ (quartExp m).2.1 * r 2 ^ (quartExp m).2.2

/-- The fourteen quartic monomials other than `r₂⁴` are linearly independent. -/
theorem quartic_r_independent :
    LinearIndependent ℂ (fun a : Fin 14 => quarticMonomial a.castSucc) := by
  apply W2.lift_independence_on y0_ne _ quartics_independent _ (fun τ ↦ y 0 τ ^ 4)
    (fun _ h ↦ pow_ne_zero 4 h)
  intro a τ hτ
  rw [quarticMonomial, ((((hasVal_r 0).pow (quartExp a.castSucc).1).mul
    ((hasVal_r 1).pow (quartExp a.castSucc).2.1)).mul
    ((hasVal_r 2).pow (quartExp a.castSucc).2.2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  simp only [Pi.mul_apply, Pi.pow_apply, QM_apply]
  fin_cases a <;> simp [quartExp, quads, pairs] <;> field_simp

/-- Splits `HasValOn P ?v`, for `P` a polynomial expression in the `rᵢ`, into its atoms. -/
local macro "hasval" : tactic =>
  `(tactic| repeat' first | with_reducible apply W2.HasValOn.sub |
      with_reducible apply W2.HasValOn.add | with_reducible apply W2.HasValOn.pow |
      with_reducible apply W2.HasValOn.mul | with_reducible apply W2.HasValOn.neg |
      with_reducible apply W2.HasValOn.ofNat | with_reducible apply hasVal_r)

/-- **The plane quartic:** `F(r₀, r₁, r₂) = 0`. -/
theorem r_quartic : Fq (r 0) (r 1) (r 2) = 0 := by
  simp only [Fq]
  apply W2.HasValOn.eq_zero y0_ne
  · hasval
  · intro τ hτ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply, Pi.neg_apply]
    field_simp
    linear_combination y_quartic τ

/-- `r₀ = 1`. -/
theorem r_zero : r 0 = 1 := W2.rho_self y0_ne

end
end Paper60.OpusBases.X34

#print axioms Paper60.OpusBases.X34.r_mem
#print axioms Paper60.OpusBases.X34.r_independent
#print axioms Paper60.OpusBases.X34.products_r_independent
#print axioms Paper60.OpusBases.X34.quartic_r_independent
#print axioms Paper60.OpusBases.X34.r_quartic
#print axioms Paper60.OpusBases.X34.r_zero
#print axioms Paper60.OpusBases.X34.poles_degree
#print axioms Paper60.OpusBases.X34.poles_nonneg
