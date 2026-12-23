import Paper60.OpusBases.X44.Poles

/-! # The canonical coordinates on the compact curve X₀(44)

`rᵢ = yᵢ / η(4τ)²η(44τ)²` lie in the Riemann–Roch space of the degree-six divisor `poles`. They
are linearly independent, as are the nine products in `pairs` and the fifteen cubic products in
`triples`. They satisfy `Q(r) = 0` and `C(r) = 0` for the canonical quadric and cubic of
`X44.Forms`, and `r₃ = 1` because `y₃ = η(4τ)²η(44τ)²` is the denominator.
-/

namespace Paper60.OpusBases.X44
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane
noncomputable section

abbrev L44 := MeromorphicFunction Y

def r (i : Fin 4) : L44 := ratio (y i)

theorem r_mem (i : Fin 4) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (y i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 4) (τ : ℍ) :
    r i (pt τ) = ((y i τ / denom τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → L44) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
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
  apply lift_independence _ products_independent _ (fun τ => denom τ ^ 2)
    (fun τ => pow_ne_zero 2 (denom_ne_zero τ))
  intro a τ
  rw [mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change _ = y (pairs a).1 τ * y (pairs a).2 τ / denom τ ^ 2
  ring

theorem cubic_r_independent :
    LinearIndependent ℂ
      (fun a : Fin 15 => r (triples a).1 * r (triples a).2.1 * r (triples a).2.2) := by
  apply lift_independence _ cubic_independent _ (fun τ => denom τ ^ 3)
    (fun τ => pow_ne_zero 3 (denom_ne_zero τ))
  intro a τ
  rw [mul_apply_of_eq_coe (mul_apply_of_eq_coe (r_apply (triples a).1 τ)
    (r_apply (triples a).2.1 τ)) (r_apply (triples a).2.2 τ)]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change _ = y (triples a).1 τ * y (triples a).2.1 τ * y (triples a).2.2 τ / denom τ ^ 3
  ring

private theorem ext_interior {F G : L44} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

/-! ### Evaluating polynomial expressions in the `rᵢ` on the interior -/

/-- `F` takes the finite value `v τ` at the image of every `τ ∈ ℍ`. -/
private def HasVal (F : L44) (v : ℍ → ℂ) : Prop := ∀ τ, F (pt τ) = ((v τ : ℂ) : OnePoint ℂ)

private theorem HasVal.add {F F' : L44} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F + F') (v + v') := fun τ ↦ add_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.sub {F F' : L44} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F - F') (v - v') := fun τ ↦ sub_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.mul {F F' : L44} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F * F') (v * v') := fun τ ↦ mul_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.pow {F : L44} {v : ℍ → ℂ} (h : HasVal F v) (n : ℕ) :
    HasVal (F ^ n) (v ^ n) := fun τ ↦ pow_apply_of_eq_coe (h τ) n

private theorem HasVal.ofNat (n : ℕ) [n.AtLeastTwo] :
    HasVal (OfNat.ofNat n : L44) (fun _ ↦ (OfNat.ofNat n : ℂ)) := fun τ ↦ by
  rw [show (OfNat.ofNat n : L44) = algebraMap ℂ L44 (OfNat.ofNat n) from (map_ofNat _ n).symm]
  exact congrFun (MeromorphicFunction.coe_algebraMap (OfNat.ofNat n : ℂ)) (pt τ)

private theorem HasVal.r (i : Fin 4) : HasVal (r i) (fun τ ↦ y i τ / denom τ) :=
  r_apply i

private theorem HasVal.eq_zero {F : L44} {v : ℍ → ℂ} (h : HasVal F v) (hv : ∀ τ, v τ = 0) :
    F = 0 := by
  apply ext_interior
  intro τ
  rw [h τ, hv τ]
  exact (congrFun (MeromorphicFunction.coe_algebraMap (0 : ℂ)) (pt τ)).symm.trans
    (by rw [map_zero])

/-- **The quadric:** `r₁² − r₀r₂ − 2r₁r₃ + 3r₃² = 0`. -/
theorem r_quad : r 1 ^ 2 - r 0 * r 2 - 2 * r 1 * r 3 + 3 * r 3 ^ 2 = 0 := by
  apply HasVal.eq_zero
  · repeat' first | with_reducible apply HasVal.sub | with_reducible apply HasVal.add |
      with_reducible apply HasVal.pow | with_reducible apply HasVal.mul |
      with_reducible apply HasVal.ofNat | with_reducible apply HasVal.r
  · intro τ
    have hd := denom_ne_zero τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_quad τ

/-- **The cubic:** `r₁³ − r₀²r₃ − r₂²r₃ + 2r₃³ = 0`. -/
theorem r_cubic : r 1 ^ 3 - r 0 ^ 2 * r 3 - r 2 ^ 2 * r 3 + 2 * r 3 ^ 3 = 0 := by
  apply HasVal.eq_zero
  · repeat' first | with_reducible apply HasVal.sub | with_reducible apply HasVal.add |
      with_reducible apply HasVal.pow | with_reducible apply HasVal.mul |
      with_reducible apply HasVal.ofNat | with_reducible apply HasVal.r
  · intro τ
    have hd := denom_ne_zero τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.mul_apply, Pi.pow_apply]
    field_simp
    linear_combination y_cubic τ

theorem ratio_denom : ratio denom = 1 := by
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L44).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

/-- `r₃ = 1`, since `y₃ = η(4τ)²η(44τ)²` is the denominator. -/
theorem r_three : r 3 = 1 := by
  rw [r, y_three_eq_denom, ratio_denom]

end
end Paper60.OpusBases.X44

#print axioms Paper60.OpusBases.X44.r_mem
#print axioms Paper60.OpusBases.X44.r_independent
#print axioms Paper60.OpusBases.X44.products_r_independent
#print axioms Paper60.OpusBases.X44.cubic_r_independent
#print axioms Paper60.OpusBases.X44.r_quad
#print axioms Paper60.OpusBases.X44.r_cubic
#print axioms Paper60.OpusBases.X44.r_three
#print axioms Paper60.OpusBases.X44.poles_degree
#print axioms Paper60.OpusBases.X44.poles_nonneg
