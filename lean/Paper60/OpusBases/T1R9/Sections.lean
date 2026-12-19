import Paper60.OpusBases.T1R9.Coords
import Paper60.OpusBases.W2.All
import Paper60.OpusBases.T1R9.Quad

/-! # The canonical coordinates on the compact curve `X_Δ(31)` (Table 1, row 9)

The coordinates are the `W2` ratios `rᵢ = xᵢ/x₀ = W2.rho x₀ xᵢ` of the cusp forms of
`T1R9.Coords`. They lie in the Riemann–Roch space of the canonical divisor `poles = W2.canDiv x₀`
(effective, of degree `2·6 − 2 = 10`). They are linearly independent, as are the fifteen
quadratic monomials `pairs` (`W2.lift_independence_on`). They satisfy the six quadrics
(`W2.HasValOn.eq_zero`), and `r₀ = 1`. -/

namespace Paper60.OpusBases.T1R9

open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane

noncomputable section

abbrev Y := Analytic.Curve H

abbrev L := MeromorphicFunction Y

/-- `rᵢ = xᵢ/x₀`. -/
def r (i : Fin 6) : L := W2.rho (x 0) (x i)

/-- The canonical divisor `div(x₀ dτ)`. -/
def poles : Divisor ℂ L := W2.canDiv (x 0) x0_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg x0_ne

theorem poles_degree : Divisor.degree poles = 10 := by
  rw [poles, W2.degree_canDiv, OpusFour.Table1Mask.T1Row9.genus_H]
  norm_num

theorem r_mem (i : Fin 6) : r i ∈ riemannRochSpace poles := W2.rho_mem x0_ne (x i)

theorem hasVal_r (i : Fin 6) : W2.HasValOn (x 0) (r i) (fun τ ↦ x i τ / x 0 τ) :=
  W2.HasValOn.rho (x i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on x0_ne Y' sections_independent r (fun τ ↦ x 0 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 15 => r (pairs a).1 * r (pairs a).2) := by
  apply W2.lift_independence_on x0_ne _ products_independent _ (fun τ ↦ x 0 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs a).1).mul (hasVal_r (pairs a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change x (pairs a).1 τ / x 0 τ * (x (pairs a).2 τ / x 0 τ) =
    x (pairs a).1 τ * x (pairs a).2 τ / x 0 τ ^ 2
  ring

theorem hasVal_sum {ι : Type*} (s : Finset ι) (F : ι → L) (v : ι → ℍ → ℂ)
    (h : ∀ i ∈ s, W2.HasValOn (x 0) (F i) (v i)) :
    W2.HasValOn (x 0) (∑ i ∈ s, F i) (∑ i ∈ s, v i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have := W2.HasValOn.const (g := x 0) (0 : ℂ)
    rw [map_zero] at this
    exact this
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

/-- The six quadrics in the form used by `T1R9.card_le`. -/
theorem r_quadL (k : Fin 6) : quadL (QC k) r = 0 := by
  apply W2.HasValOn.eq_zero x0_ne (v := fun τ ↦ ∑ a, ∑ b, (QZ k a b : ℂ) *
    (x a τ / x 0 τ * (x b τ / x 0 τ)))
  · have e : quadL (QC k) r =
        ∑ a, ∑ b, algebraMap ℂ L (QZ k a b : ℂ) * (r a * r b) := by
      simp only [quadL, QC_apply, Algebra.smul_def]
    rw [e]
    have h := hasVal_sum Finset.univ _ _ (fun a _ => hasVal_sum Finset.univ _ _
      (fun b _ => (W2.HasValOn.const (g := x 0) (QZ k a b : ℂ)).mul
        ((hasVal_r a).mul (hasVal_r b))))
    convert h using 1
    funext τ
    simp only [Finset.sum_apply, Pi.mul_apply]
  · intro τ hτ
    have hq := x_quad k τ
    have : ∑ a, ∑ b, (QZ k a b : ℂ) * (x a τ / x 0 τ * (x b τ / x 0 τ)) =
        (∑ a, ∑ b, (QZ k a b : ℂ) * (x a τ * x b τ)) / x 0 τ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun b _ => ?_
      field_simp
    rw [this, hq, zero_div]

/-- `r₀ = 1`. -/
theorem r_zero : r 0 = 1 := W2.rho_self x0_ne

end

end Paper60.OpusBases.T1R9
