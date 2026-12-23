import Paper60.OpusBases.X98.Forms
import Paper60.OpusBases.X98.Quad
import Paper60.OpusBases.W2.All
import Paper60.X0Batch.Genera

/-! # The canonical coordinates on the compact curve X₀(98)

The coordinates are the `W2` ratios `rᵢ = yᵢ/y₆ = W2.rho y₆ yᵢ` of the forms of `X98.Forms`. They
lie in the Riemann–Roch space of the canonical divisor `poles = W2.canDiv y₆` (effective, of degree
`2·7 − 2 = 12`). They are linearly independent, as are the eighteen products in `pairs`
(`W2.lift_independence_on`). They satisfy the ten quadrics `quadL (QC k) r = 0`
(`W2.HasValOn.eq_zero`), and `r₆ = 1`. -/

namespace Paper60.OpusBases.X98
open TauCeti TauCeti.RiemannSurface UpperHalfPlane
open scoped UpperHalfPlane
noncomputable section

abbrev Y := Analytic.Curve H

abbrev L98 := MeromorphicFunction Y

/-- `rᵢ = yᵢ/y₆`. -/
def r (i : Fin 7) : L98 := W2.rho (y 6) (y i)

/-- The canonical divisor `div(y₆ dτ)`. -/
def poles : Divisor ℂ L98 := W2.canDiv (y 6) y6_ne

theorem poles_nonneg : 0 ≤ poles := W2.canDiv_nonneg y6_ne

theorem poles_degree : Divisor.degree poles = 12 := by
  rw [poles, W2.degree_canDiv, X0Batch.genus98]
  norm_num

theorem r_mem (i : Fin 7) : r i ∈ riemannRochSpace poles := W2.rho_mem y6_ne (y i)

theorem hasVal_r (i : Fin 7) : W2.HasValOn (y 6) (r i) (fun τ ↦ y i τ / y 6 τ) :=
  W2.HasValOn.rho (y i)

theorem r_independent : LinearIndependent ℂ r :=
  W2.lift_independence_on y6_ne Y' sections_independent r (fun τ ↦ y 6 τ) (fun _ h ↦ h)
    hasVal_r

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2) := by
  apply W2.lift_independence_on y6_ne _ products_independent _ (fun τ ↦ y 6 τ ^ 2)
    (fun _ h ↦ pow_ne_zero 2 h)
  intro a τ hτ
  rw [((hasVal_r (pairs a).1).mul (hasVal_r (pairs a).2)) τ hτ]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change y (pairs a).1 τ / y 6 τ * (y (pairs a).2 τ / y 6 τ) =
    y (pairs a).1 τ * y (pairs a).2 τ / y 6 τ ^ 2
  ring

theorem hasVal_zero : W2.HasValOn (y 6) (0 : L98) (fun _ ↦ 0) := by
  have := W2.HasValOn.const (g := y 6) (0 : ℂ)
  rwa [map_zero] at this

theorem hasVal_smul (c : ℂ) {F : L98} {v : ℍ → ℂ} (h : W2.HasValOn (y 6) F v) :
    W2.HasValOn (y 6) (c • F) (fun τ ↦ c * v τ) := by
  rw [Algebra.smul_def]
  exact (W2.HasValOn.const c).mul h

theorem hasVal_sum {ι : Type*} (s : Finset ι) {F : ι → L98} {v : ι → ℍ → ℂ}
    (h : ∀ i, W2.HasValOn (y 6) (F i) (v i)) :
    W2.HasValOn (y 6) (∑ i ∈ s, F i) (fun τ ↦ ∑ i ∈ s, v i τ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasVal_zero
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have e : (fun τ ↦ ∑ i ∈ insert a s, v i τ) = v a + fun τ ↦ ∑ i ∈ s, v i τ := by
      funext τ
      rw [Finset.sum_insert ha]
      rfl
    rw [e]
    exact (h a).add ih

/-- **The ten quadrics** hold for the coordinates. -/
theorem r_quad (k : Fin 10) : quadL (QC k) r = 0 := by
  apply W2.HasValOn.eq_zero y6_ne (v := fun τ ↦ ∑ i, ∑ j, QC k i j * (y i τ / y 6 τ *
    (y j τ / y 6 τ)))
  · exact hasVal_sum _ fun i ↦ hasVal_sum _ fun j ↦ hasVal_smul _ ((hasVal_r i).mul (hasVal_r j))
  · intro τ hτ
    have h := y_quad k τ
    have e : ∑ i, ∑ j, QC k i j * (y i τ / y 6 τ * (y j τ / y 6 τ)) =
        (∑ i, ∑ j, (QZ k i j : ℂ) * (y i τ * y j τ)) / y 6 τ ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [QC_apply]
      field_simp
    rw [e, h, zero_div]

/-- `r₆ = 1`. -/
theorem r_six : r 6 = 1 := W2.rho_self y6_ne

end
end Paper60.OpusBases.X98

#print axioms Paper60.OpusBases.X98.r_mem
#print axioms Paper60.OpusBases.X98.r_independent
#print axioms Paper60.OpusBases.X98.products_r_independent
#print axioms Paper60.OpusBases.X98.r_quad
#print axioms Paper60.OpusBases.X98.r_six
#print axioms Paper60.OpusBases.X98.poles_degree
#print axioms Paper60.OpusBases.X98.poles_nonneg
