import Paper60.OpusBases.X54.Poles

/-! # The canonical coordinates on the compact curve X₀(54)

`rᵢ = yᵢ / e₁` lie in the Riemann–Roch space of the degree-six divisor `poles`. They are linearly
independent, as are the nine products in `pairs`. They satisfy `r₀ r₃ = r₁ r₂` and
`r₀³ − 8 r₁³ + r₂³ + r₃³ = 0`, and `r₁ = 1` because `y₁ = e₁` is the denominator.
-/

namespace Paper60.OpusBases.X54
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane
noncomputable section

abbrev L54 := MeromorphicFunction Y

def r (i : Fin 4) : L54 := ratio (y i)

theorem r_mem (i : Fin 4) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (y i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 4) (τ : ℍ) :
    r i (pt τ) = ((y i τ / denom τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → L54) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
    (hx : ∀ i τ, x i (pt τ) = ((m i τ / d τ : ℂ) : OnePoint ℂ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  ext τ
  let ev : ModularForm G k →ₗ[ℂ] ℂ :=
    { toFun f := f τ, map_add' := by intros; rfl, map_smul' := by intros; rfl }
  change ev _ = ev 0
  rw [map_sum, map_zero]
  simp only [map_smul, smul_eq_mul]
  have he (i : ι) (_ : i ∈ Finset.univ) :
      (c i • x i) (pt τ) = ((c i * (ev (m i) / d τ) : ℂ) : OnePoint ℂ) := by
    rw [Algebra.smul_def]
    exact mul_apply_of_eq_coe (congrFun (coe_algebraMap (c i)) _) (hx i τ)
  have e := sum_apply_of_eq_coe he
  rw [hc] at e
  simpa [← mul_div_assoc, ← Finset.sum_div, hd, div_eq_zero_iff] using e.symm

theorem r_independent : LinearIndependent ℂ r :=
  lift_independence _ sections_independent r (fun τ => denom τ) denom_ne_zero r_apply

theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 9 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ products_independent _ (fun τ => denom τ * denom τ)
    (fun τ => mul_ne_zero (denom_ne_zero τ) (denom_ne_zero τ))
  intro a τ
  have he := mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)
  rw [div_mul_div_comm] at he
  exact he

private theorem ext_interior {F G : L54} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

/-- **The quadric:** `r₀ r₃ = r₁ r₂`. -/
theorem r_quad : r 0 * r 3 = r 1 * r 2 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  rw [mul_apply_of_eq_coe (r_apply 0 τ) (r_apply 3 τ),
    mul_apply_of_eq_coe (r_apply 1 τ) (r_apply 2 τ), OnePoint.coe_eq_coe]
  have h := y_quad τ
  field_simp
  linear_combination h

private theorem r_cubic_sum : r 0 ^ 3 + r 2 ^ 3 + r 3 ^ 3 = 8 * r 1 ^ 3 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  have h8 : (8 : L54) (pt τ) = ((8 : ℂ) : OnePoint ℂ) := by
    rw [show (8 : L54) = algebraMap ℂ L54 8 from (map_ofNat _ 8).symm]
    exact congrFun (MeromorphicFunction.coe_algebraMap (8 : ℂ)) (pt τ)
  have p0 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 0 τ) 3
  have p1 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 1 τ) 3
  have p2 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 2 τ) 3
  have p3 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 3 τ) 3
  rw [add_apply_of_eq_coe (add_apply_of_eq_coe p0 p2) p3, mul_apply_of_eq_coe h8 p1,
    OnePoint.coe_eq_coe]
  have h := y_cubic τ
  field_simp
  linear_combination h

/-- **The cubic:** `r₀³ − 8 r₁³ + r₂³ + r₃³ = 0`. -/
theorem r_cubic : r 0 ^ 3 - 8 * r 1 ^ 3 + r 2 ^ 3 + r 3 ^ 3 = 0 := by
  linear_combination r_cubic_sum

theorem ratio_denom : ratio denom = 1 := by
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L54).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

/-- `r₁ = 1`, since `y₁ = e₁` is the denominator. -/
theorem r_one : r 1 = 1 := by
  have hy : y 1 = denom := by
    ext τ
    rw [y_one]
    rfl
  rw [r, hy, ratio_denom]

end
end Paper60.OpusBases.X54

#print axioms Paper60.OpusBases.X54.r_quad
#print axioms Paper60.OpusBases.X54.r_cubic
#print axioms Paper60.OpusBases.X54.products_r_independent
#print axioms Paper60.OpusBases.X54.r_one
#print axioms Paper60.OpusBases.X54.r_independent
#print axioms Paper60.OpusBases.X54.r_mem
