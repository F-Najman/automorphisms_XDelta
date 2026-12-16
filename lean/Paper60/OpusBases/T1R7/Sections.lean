import Paper60.OpusBases.T1R7.Poles

/-! # The canonical coordinates on the compact curve `X_Δ(28)` (Table 1, row 7)

`rᵢ = yᵢ / W` (`y = (Y, W, X, Z)`) lie in the Riemann–Roch space of the degree-six divisor
`poles`. They are linearly independent, as are the nine products in `pairs` (all but `r₁²`).
They satisfy the cone `r₀ r₂ = r₁²` and the cubic `r₃³ + 5 r₁² r₃ − r₁ (7 r₂² − r₀²) = 0`, and
`r₁ = 1` because `y₁ = W` is the denominator.
-/

namespace Paper60.OpusBases.T1R7
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane
noncomputable section

/-- The function field of `X_Δ(28)`. -/
abbrev L28 := MeromorphicFunction Y

/-- The canonical coordinates `r = (Y, W, X, Z)/W`. -/
def r (i : Fin 4) : L28 := ratio (y i)

theorem r_mem (i : Fin 4) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (y i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 4) (τ : ℍ) :
    r i (pt τ) = ((y i τ / denom τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → L28) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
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

private theorem ext_interior {F G : L28} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

/-- **The cone:** `r₀ r₂ = r₁²` (`XY = W²`). -/
theorem r_quad : r 0 * r 2 = r 1 ^ 2 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  rw [mul_apply_of_eq_coe (r_apply 0 τ) (r_apply 2 τ),
    MeromorphicFunction.pow_apply_of_eq_coe (r_apply 1 τ) 2, OnePoint.coe_eq_coe]
  have h := y_quad τ
  field_simp
  linear_combination h

private theorem const_apply (c : ℂ) (τ : ℍ) :
    (algebraMap ℂ L28 c) (pt τ) = ((c : ℂ) : OnePoint ℂ) :=
  congrFun (MeromorphicFunction.coe_algebraMap c) (pt τ)

private theorem r_cubic_sum :
    r 3 ^ 3 + 5 * r 1 ^ 2 * r 3 + r 1 * r 0 ^ 2 = 7 * (r 1 * r 2 ^ 2) := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  have h5 : (5 : L28) (pt τ) = ((5 : ℂ) : OnePoint ℂ) := by
    rw [show (5 : L28) = algebraMap ℂ L28 5 from (map_ofNat _ 5).symm]
    exact const_apply 5 τ
  have h7 : (7 : L28) (pt τ) = ((7 : ℂ) : OnePoint ℂ) := by
    rw [show (7 : L28) = algebraMap ℂ L28 7 from (map_ofNat _ 7).symm]
    exact const_apply 7 τ
  have p0 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 0 τ) 2
  have p1 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 1 τ) 2
  have p2 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 2 τ) 2
  have p3 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 3 τ) 3
  rw [add_apply_of_eq_coe (add_apply_of_eq_coe p3
      (mul_apply_of_eq_coe (mul_apply_of_eq_coe h5 p1) (r_apply 3 τ)))
      (mul_apply_of_eq_coe (r_apply 1 τ) p0),
    mul_apply_of_eq_coe h7 (mul_apply_of_eq_coe (r_apply 1 τ) p2), OnePoint.coe_eq_coe]
  have h := y_cubic τ
  field_simp
  linear_combination h

/-- **The cubic:** `r₃³ + 5 r₁² r₃ − r₁ (7 r₂² − r₀²) = 0` (`Z³ + 5W²Z = W(7X² − Y²)`). -/
theorem r_cubic : r 3 ^ 3 + 5 * r 1 ^ 2 * r 3 - r 1 * (7 * r 2 ^ 2 - r 0 ^ 2) = 0 := by
  linear_combination r_cubic_sum

theorem ratio_denom : ratio denom = 1 := by
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L28).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

/-- `r₁ = 1`, since `y₁ = W` is the denominator. -/
theorem r_one : r 1 = 1 := by
  have hy : y 1 = denom := by
    ext τ
    rw [y_one]
    rfl
  rw [r, hy, ratio_denom]

end
end Paper60.OpusBases.T1R7

#print axioms Paper60.OpusBases.T1R7.r_mem
#print axioms Paper60.OpusBases.T1R7.r_independent
#print axioms Paper60.OpusBases.T1R7.products_r_independent
#print axioms Paper60.OpusBases.T1R7.r_quad
#print axioms Paper60.OpusBases.T1R7.r_cubic
#print axioms Paper60.OpusBases.T1R7.r_one
