import Paper60.OpusBases.T1R6.Poles

/-! # Table 1 row 6: the canonical coordinates on the compact curve `X_Δ(28)`, `Δ = {±1, ±13}`

`rᵢ = xᵢ / x₁` (`x₀ = η₁η₂η₇η₁₄ + η₂η₄η₁₄η₂₈`, `x₁ = η₂η₄η₁₄η₂₈`, `x₂ = g`, `x₃ = ḡ`) lie in the
Riemann–Roch space of the degree-six divisor `poles`. They are linearly independent, as are the
nine products in `pairs` (all monomials of degree two except `r₂r₃`). They satisfy

  `r₂ r₃ = r₀² + 3 r₁²`,
  `r₀³ − 9 r₀ r₁² + (1 + 3ω) r₂³ − (2 + 3ω) r₃³ = 0`   (`ω = (−1 + √−3)/2`, `−(2 + 3ω) = 1 + 3ω̄`),

and `r₁ = 1` because `x₁` is the denominator.
-/

namespace Paper60.OpusBases.T1R6
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction Paper60.L21
open scoped UpperHalfPlane
noncomputable section

/-- The function field of `X_Δ(28)`. -/
abbrev L := MeromorphicFunction Y

/-- The coordinates `rᵢ = xᵢ / x₁`. -/
def r (i : Fin 4) : L := ratio (x i)

theorem r_mem (i : Fin 4) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (x i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 4) (τ : ℍ) :
    r i (pt τ) = ((X' i τ / denom τ : ℂ) : OnePoint ℂ) := by
  rw [← x_apply]
  exact ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm HG k) (hm : LinearIndependent ℂ m)
    (x : ι → L) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
    (hx : ∀ i τ, x i (pt τ) = ((m i τ / d τ : ℂ) : OnePoint ℂ)) :
    LinearIndependent ℂ x := by
  rw [Fintype.linearIndependent_iff] at hm ⊢
  intro c hc
  apply hm c
  ext τ
  let ev : ModularForm HG k →ₗ[ℂ] ℂ :=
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

private theorem ext_interior {F G : L} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

private theorem ofNat_apply (n : ℕ) [n.AtLeastTwo] (τ : ℍ) :
    (OfNat.ofNat n : L) (pt τ) = ((OfNat.ofNat n : ℂ) : OnePoint ℂ) := by
  rw [show (OfNat.ofNat n : L) = algebraMap ℂ L (OfNat.ofNat n) from (map_ofNat _ n).symm]
  exact congrFun (MeromorphicFunction.coe_algebraMap (OfNat.ofNat n : ℂ)) (pt τ)

private theorem const_apply (c : ℂ) (τ : ℍ) : (algebraMap ℂ L c) (pt τ) = (c : OnePoint ℂ) :=
  congrFun (MeromorphicFunction.coe_algebraMap c) (pt τ)

/-- **The quadric:** `r₂ r₃ = r₀² + 3 r₁²`. -/
theorem r_quad : r 2 * r 3 = r 0 ^ 2 + 3 * r 1 ^ 2 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  have p0 := pow_apply_of_eq_coe (r_apply 0 τ) 2
  have p1 := pow_apply_of_eq_coe (r_apply 1 τ) 2
  rw [mul_apply_of_eq_coe (r_apply 2 τ) (r_apply 3 τ),
    add_apply_of_eq_coe p0 (mul_apply_of_eq_coe (ofNat_apply 3 τ) p1), OnePoint.coe_eq_coe]
  have h : X' 2 τ * X' 3 τ = X' 0 τ ^ 2 + 3 * X' 1 τ ^ 2 := X_quad τ
  field_simp
  linear_combination h

theorem toC_one_three : toC (1, 3) = 1 + 3 * ω := by
  simp [toC_apply]

theorem toC_neg_two_neg_three : toC (-2, -3) = -(2 + 3 * ω) := by
  simp only [toC_apply, Int.cast_neg, Int.cast_ofNat]
  ring

private theorem r_cubic_sum :
    r 0 ^ 3 + algebraMap ℂ L (1 + 3 * ω) * r 2 ^ 3 =
      9 * r 0 * r 1 ^ 2 + algebraMap ℂ L (2 + 3 * ω) * r 3 ^ 3 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  have p0 := pow_apply_of_eq_coe (r_apply 0 τ) 3
  have p1 := pow_apply_of_eq_coe (r_apply 1 τ) 2
  have p2 := pow_apply_of_eq_coe (r_apply 2 τ) 3
  have p3 := pow_apply_of_eq_coe (r_apply 3 τ) 3
  rw [add_apply_of_eq_coe p0 (mul_apply_of_eq_coe (const_apply _ τ) p2),
    add_apply_of_eq_coe
      (mul_apply_of_eq_coe (mul_apply_of_eq_coe (ofNat_apply 9 τ) (r_apply 0 τ)) p1)
      (mul_apply_of_eq_coe (const_apply _ τ) p3), OnePoint.coe_eq_coe]
  have h : X' 0 τ ^ 3 - 9 * X' 0 τ * X' 1 τ ^ 2 +
      toC (1, 3) * X' 2 τ ^ 3 + toC (-2, -3) * X' 3 τ ^ 3 = 0 := X_cubic τ
  rw [toC_one_three, toC_neg_two_neg_three] at h
  field_simp
  linear_combination h

/-- **The cubic:** `r₀³ − 9 r₀ r₁² + (1 + 3ω) r₂³ − (2 + 3ω) r₃³ = 0`, with
`ω = (−1 + √−3)/2`; the last coefficient is `−(2 + 3ω) = 1 + 3ω̄`. -/
theorem r_cubic :
    r 0 ^ 3 - 9 * r 0 * r 1 ^ 2 + algebraMap ℂ L (1 + 3 * ω) * r 2 ^ 3
      - algebraMap ℂ L (2 + 3 * ω) * r 3 ^ 3 = 0 := by
  linear_combination r_cubic_sum

/-- The product of the two cubic coefficients: `(1 + 3ω)(1 + 3ω̄) = 7`. -/
theorem coeff_norm : (1 + 3 * ω) * -(2 + 3 * ω) = 7 := by
  rw [← toC_one_three, ← toC_neg_two_neg_three]
  exact c_mul_c'

theorem ratio_denom : ratio denom = 1 := by
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

/-- `r₁ = 1`, since `x₁` is the denominator. -/
theorem r_one : r 1 = 1 := by
  rw [r, x_one]
  exact ratio_denom

/-- The quadric in the affine chart `r₁ = 1`: `r₂ r₃ = r₀² + 3`. -/
theorem r_quad_affine : r 2 * r 3 = r 0 ^ 2 + 3 := by
  have h := r_quad
  rwa [r_one, one_pow, mul_one] at h

/-- The cubic in the affine chart `r₁ = 1`:
`r₀³ − 9 r₀ + (1 + 3ω) r₂³ − (2 + 3ω) r₃³ = 0`. -/
theorem r_cubic_affine :
    r 0 ^ 3 - 9 * r 0 + algebraMap ℂ L (1 + 3 * ω) * r 2 ^ 3
      - algebraMap ℂ L (2 + 3 * ω) * r 3 ^ 3 = 0 := by
  have h := r_cubic
  rwa [r_one, one_pow, mul_one] at h

end
end Paper60.OpusBases.T1R6

#print axioms Paper60.OpusBases.T1R6.r_quad
#print axioms Paper60.OpusBases.T1R6.r_cubic
#print axioms Paper60.OpusBases.T1R6.products_r_independent
#print axioms Paper60.OpusBases.T1R6.r_one
#print axioms Paper60.OpusBases.T1R6.r_independent
#print axioms Paper60.OpusBases.T1R6.r_mem
#print axioms Paper60.OpusBases.T1R6.poles_degree
#print axioms Paper60.OpusBases.T1R6.poles_nonneg
#print axioms Paper60.OpusBases.T1R6.r_quad_affine
#print axioms Paper60.OpusBases.T1R6.r_cubic_affine
