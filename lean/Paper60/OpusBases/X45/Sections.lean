import Paper60.OpusBases.X45.Poles

/-! # The canonical coordinates on the compact curve X₀(45)

`rᵢ = yᵢ / e₀` lie in the Riemann–Roch space of the degree-four divisor `poles = 2∞₁ + 2∞₅`.
They are linearly independent, as are the six quadratic monomials in `pairs` and the fourteen
quartic monomials `quarticMonomial a`, `a < 14` (all quartic monomials except `r₂⁴`). They satisfy
the plane quartic `r₀⁴ − 21r₀²r₁² + 9r₁⁴ + 7r₀²r₂² + 3r₁²r₂² + r₂⁴ = 0`, and `r₀ + r₂ = 2` because
`y₀ + y₂ = 2e₀` and `e₀` is the denominator.
-/

namespace Paper60.OpusBases.X45
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane
noncomputable section

abbrev L45 := MeromorphicFunction Y

/-- The canonical coordinates `rᵢ = yᵢ / e₀`. -/
def r (i : Fin 3) : L45 := ratio (y i)

theorem r_mem (i : Fin 3) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (y i)

/-- The quartic monomial `r₀ᵃ r₁ᵇ r₂ᶜ` with exponents `quartExp m = (a, b, c)`; `quartExp 14` is
`(0, 0, 4)`. -/
def quarticMonomial (m : Fin 15) : L45 :=
  r 0 ^ (quartExp m).1 * r 1 ^ (quartExp m).2.1 * r 2 ^ (quartExp m).2.2

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 3) (τ : ℍ) :
    r i (pt τ) = ((YM i τ / denom τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → L45) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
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

/-- The six quadratic monomials `rᵢ rⱼ`, `i ≤ j`, are linearly independent. -/
theorem products_r_independent :
    LinearIndependent ℂ (fun a : Fin 6 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ products_independent _ (fun τ => denom τ * denom τ)
    (fun τ => mul_ne_zero (denom_ne_zero τ) (denom_ne_zero τ))
  intro a τ
  have he := mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)
  rw [div_mul_div_comm] at he
  exact he

/-- The fourteen quartic monomials other than `r₂⁴` are linearly independent. -/
theorem quartic_r_independent :
    LinearIndependent ℂ (fun a : Fin 14 => quarticMonomial a.castSucc) := by
  apply lift_independence _ quartics_independent _ (fun τ => denom τ ^ 4)
    (fun τ => pow_ne_zero 4 (denom_ne_zero τ))
  intro a τ
  have h0 := pow_apply_of_eq_coe (r_apply 0 τ) (quartExp a.castSucc).1
  have h1 := pow_apply_of_eq_coe (r_apply 1 τ) (quartExp a.castSucc).2.1
  have h2 := pow_apply_of_eq_coe (r_apply 2 τ) (quartExp a.castSucc).2.2
  rw [quarticMonomial, mul_apply_of_eq_coe (mul_apply_of_eq_coe h0 h1) h2, OnePoint.coe_eq_coe,
    QM_apply]
  have hd := denom_ne_zero τ
  fin_cases a <;> simp [quartExp, quads, pairs] <;> field_simp

private theorem ext_interior {F G : L45} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

private theorem const_apply (c : ℂ) (τ : ℍ) :
    (algebraMap ℂ L45 c) (pt τ) = ((c : ℂ) : OnePoint ℂ) :=
  congrFun (MeromorphicFunction.coe_algebraMap c) (pt τ)

private theorem r_quartic_sum :
    r 0 ^ 4 + 9 * r 1 ^ 4 + 7 * r 0 ^ 2 * r 2 ^ 2 + 3 * r 1 ^ 2 * r 2 ^ 2 + r 2 ^ 4 =
      21 * r 0 ^ 2 * r 1 ^ 2 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  have c3 := const_apply 3 τ
  have c7 := const_apply 7 τ
  have c9 := const_apply 9 τ
  have c21 := const_apply 21 τ
  rw [map_ofNat] at c3 c7 c9 c21
  have p02 := pow_apply_of_eq_coe (r_apply 0 τ) 2
  have p04 := pow_apply_of_eq_coe (r_apply 0 τ) 4
  have p12 := pow_apply_of_eq_coe (r_apply 1 τ) 2
  have p14 := pow_apply_of_eq_coe (r_apply 1 τ) 4
  have p22 := pow_apply_of_eq_coe (r_apply 2 τ) 2
  have p24 := pow_apply_of_eq_coe (r_apply 2 τ) 4
  rw [add_apply_of_eq_coe (add_apply_of_eq_coe (add_apply_of_eq_coe
      (add_apply_of_eq_coe p04 (mul_apply_of_eq_coe c9 p14))
      (mul_apply_of_eq_coe (mul_apply_of_eq_coe c7 p02) p22))
      (mul_apply_of_eq_coe (mul_apply_of_eq_coe c3 p12) p22)) p24,
    mul_apply_of_eq_coe (mul_apply_of_eq_coe c21 p02) p12, OnePoint.coe_eq_coe]
  have h := YM_quartic τ
  field_simp
  linear_combination h

/-- **The plane quartic:** `r₀⁴ − 21r₀²r₁² + 9r₁⁴ + 7r₀²r₂² + 3r₁²r₂² + r₂⁴ = 0`. -/
theorem r_quartic :
    r 0 ^ 4 - 21 * r 0 ^ 2 * r 1 ^ 2 + 9 * r 1 ^ 4 + 7 * r 0 ^ 2 * r 2 ^ 2 +
      3 * r 1 ^ 2 * r 2 ^ 2 + r 2 ^ 4 = 0 := by
  linear_combination r_quartic_sum

/-- **The denominator relation:** `r₀ + r₂ = 2`, since `y₀ + y₂ = 2e₀`. -/
theorem r0_add_r2 : r 0 + r 2 = 2 := by
  apply ext_interior
  intro τ
  have hd := denom_ne_zero τ
  have c2 := const_apply 2 τ
  rw [map_ofNat] at c2
  rw [add_apply_of_eq_coe (r_apply 0 τ) (r_apply 2 τ), c2, OnePoint.coe_eq_coe]
  have h := y0_add_y2 τ
  change YM 0 τ + YM 2 τ = 2 * denom τ at h
  field_simp
  linear_combination h

end
end Paper60.OpusBases.X45

#print axioms Paper60.OpusBases.X45.r_mem
#print axioms Paper60.OpusBases.X45.poles_nonneg
#print axioms Paper60.OpusBases.X45.poles_degree
#print axioms Paper60.OpusBases.X45.r_independent
#print axioms Paper60.OpusBases.X45.products_r_independent
#print axioms Paper60.OpusBases.X45.quartic_r_independent
#print axioms Paper60.OpusBases.X45.r_quartic
#print axioms Paper60.OpusBases.X45.r0_add_r2
