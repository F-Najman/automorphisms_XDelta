import Paper60.OpusBases.X81.Poles

/-! # The canonical coordinates on the compact curve X₀(81)

`rᵢ = yᵢ / e₂` lie in the Riemann–Roch space of the degree-six divisor `poles`. They are linearly
independent, as are the nine products in `pairs`. They satisfy `r₀ r₂ = r₁²` and
`r₃³ = r₂³ + 9 r₁³ + 27 r₀³`, and `r₁ = 3` because `y₁ = 3 e₂`.
-/

namespace Paper60.OpusBases.X81
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane
noncomputable section

abbrev L81 := MeromorphicFunction Y

def r (i : Fin 4) : L81 := ratio (y i)

theorem r_mem (i : Fin 4) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (y i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 4) (τ : ℍ) :
    r i (pt τ) = ((y i τ / denom τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → L81) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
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

private theorem ext_interior {F G : L81} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

/-- **The cone:** `r₀ r₂ = r₁²`. -/
theorem r_quad : r 0 * r 2 = r 1 ^ 2 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  rw [mul_apply_of_eq_coe (r_apply 0 τ) (r_apply 2 τ),
    MeromorphicFunction.pow_apply_of_eq_coe (r_apply 1 τ) 2, OnePoint.coe_eq_coe]
  have h := y_quad τ
  field_simp
  linear_combination h

/-- **The cyclic cubic:** `r₃³ = r₂³ + 9 r₁³ + 27 r₀³`. -/
theorem r_cubic : r 3 ^ 3 = r 2 ^ 3 + 9 * r 1 ^ 3 + 27 * r 0 ^ 3 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  have h9 : (9 : L81) (pt τ) = ((9 : ℂ) : OnePoint ℂ) := by
    rw [show (9 : L81) = algebraMap ℂ L81 9 from (map_ofNat _ 9).symm]
    exact congrFun (MeromorphicFunction.coe_algebraMap (9 : ℂ)) (pt τ)
  have h27 : (27 : L81) (pt τ) = ((27 : ℂ) : OnePoint ℂ) := by
    rw [show (27 : L81) = algebraMap ℂ L81 27 from (map_ofNat _ 27).symm]
    exact congrFun (MeromorphicFunction.coe_algebraMap (27 : ℂ)) (pt τ)
  have p0 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 0 τ) 3
  have p1 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 1 τ) 3
  have p2 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 2 τ) 3
  have p3 := MeromorphicFunction.pow_apply_of_eq_coe (r_apply 3 τ) 3
  rw [p3, add_apply_of_eq_coe (add_apply_of_eq_coe p2 (mul_apply_of_eq_coe h9 p1))
    (mul_apply_of_eq_coe h27 p0), OnePoint.coe_eq_coe]
  have h := y_cubic τ
  field_simp
  linear_combination h

theorem ratio_denom : ratio denom = 1 := by
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L81).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

/-- `r₁ = 3`, since `y₁ = 3 e₂`. -/
theorem r_one : r 1 = 3 := by
  have hy : y 1 = (3 : ℂ) • denom := by
    ext τ
    rw [y_one]
    rfl
  have h : r 1 = ratioLinear ((3 : ℂ) • denom) := by
    rw [← hy]
    rfl
  rw [h, map_smul]
  change (3 : ℂ) • ratio denom = 3
  rw [ratio_denom, Algebra.smul_def, mul_one, map_ofNat]

end
end Paper60.OpusBases.X81

#print axioms Paper60.OpusBases.X81.r_quad
#print axioms Paper60.OpusBases.X81.r_cubic
#print axioms Paper60.OpusBases.X81.products_r_independent
