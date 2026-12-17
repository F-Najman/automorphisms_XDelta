import Paper60.OpusBases.W2.Eval

/-! # Canonical coordinates from weight-two cusp forms on any modular curve

For a finite-index `H ≤ SL(2, ℤ)` and a nonzero weight-two cusp form `g` on `H`, the quotients
`f/g` of weight-two cusp forms lie in the Riemann–Roch space of an effective divisor of degree
`2 genus − 2` on `X(H)` (`canonical_coordinates`). There is no assumption on `g`: it may vanish on
the upper half-plane, and `H` may have elliptic points. This replaces the eta-quotient
denominators of the earlier canonical-coordinate files (`X54`, `X60`, …), which need a weight-two
form without zeros on `ℍ`.

* `W2.Elliptic`: weight-two forms vanish to order `≡ −1` modulo the elliptic order
  (`dvd_order_add_one`), from Tau Ceti's elliptic automorphy sheaf (vendored in `W2.Vendor`).
* `W2.Orders`, `W2.Cusp`: orders of `f⁶/Δ` at interior points and at cusps.
* `W2.Canonical`: the divisor `D_g` (`6 D_g = div(g⁶/Δ) + C`), its degree by the genus formula,
  and `f/g ∈ L(D_g)`.
* `W2.Eval`: linearity and injectivity of `f ↦ f/g`, evaluation where `g ≠ 0` (`HasValOn`),
  transfer of linear independence, and ratios of forms of weight `k ∣ 12`.
-/

namespace Paper60.OpusBases.W2

open TauCeti TauCeti.RiemannSurface
open scoped MatrixGroups

variable {H : Subgroup SL(2, ℤ)} [H.FiniteIndex]

/-- **Canonical coordinates from a weight-two cusp form.** For every nonzero weight-two cusp form
`g` on a finite-index `H ≤ SL(2, ℤ)` there is an effective divisor `D` of degree `2 genus − 2` on
`X(H)` with `f/g ∈ L(D)` for every weight-two cusp form `f`. The map `f ↦ f/g` is linear and
injective, and `f/g` takes the value `f(τ)/g(τ)` wherever `g(τ) ≠ 0`. -/
theorem canonical_coordinates
    (g : CuspForm (H.map (Matrix.SpecialLinearGroup.mapGL ℝ)) 2) (hg : g ≠ 0) :
    ∃ D : Divisor ℂ (MeromorphicFunction (Analytic.Curve H)), 0 ≤ D ∧
      Divisor.degree D = 2 * (Analytic.genus H : ℤ) - 2 ∧
      (∀ f, rhoLinear g f ∈ riemannRochSpace D) ∧ Function.Injective (rhoLinear g) ∧
      ∀ f τ, g τ ≠ 0 → rhoLinear g f (pt H τ) = ((f τ / g τ : ℂ) : OnePoint ℂ) :=
  ⟨canDiv g hg, canDiv_nonneg hg, degree_canDiv hg, rho_mem hg, rhoLinear_injective hg,
    fun f _ hτ ↦ rho_apply g f hτ⟩

end Paper60.OpusBases.W2

#print axioms Paper60.OpusBases.W2.canonical_coordinates
#print axioms Paper60.OpusBases.W2.lift_independence_on
#print axioms Paper60.OpusBases.W2.HasValOn.eq_zero
#print axioms Paper60.OpusBases.W2.HasValOn.ratioK
#print axioms Paper60.OpusBases.W2.rho_notMem_range
