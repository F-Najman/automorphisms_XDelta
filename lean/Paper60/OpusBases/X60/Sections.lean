import Paper60.OpusBases.X60.Poles

/-! # The canonical coordinates on the compact curve X₀(60)

`rᵢ = yᵢ / e₅` lie in the Riemann–Roch space of the degree-twelve divisor `poles` (the twelve
cusps). They are linearly independent, as are the eighteen products in `pairs`. They satisfy the
ten quadrics `Q₀, …, Q₉` of `X60.Forms` (`r_Q0`, …, `r_Q9`), and `r₁ − r₃ − r₅ = 1` because
`y₁ − y₃ − y₅ = e₅` is the denominator.
-/

namespace Paper60.OpusBases.X60
open TauCeti.RiemannSurface UpperHalfPlane Subgroup.CompactifiedQuotient
open MeromorphicFunction
open scoped UpperHalfPlane
noncomputable section

abbrev L60 := MeromorphicFunction Y

def r (i : Fin 7) : L60 := ratio (y i)

theorem r_mem (i : Fin 7) : r i ∈ TauCeti.riemannRochSpace poles := ratio_mem (y i)

private def pt (τ : ℍ) : Y := ofQuotient (Quotient.mk _ τ)

private theorem r_apply (i : Fin 7) (τ : ℍ) :
    r i (pt τ) = ((y i τ / denom τ : ℂ) : OnePoint ℂ) :=
  ratio_apply_ofQuotient _ _

private theorem lift_independence {ι : Type*} [Fintype ι] {k : ℤ}
    (m : ι → ModularForm G k) (hm : LinearIndependent ℂ m)
    (x : ι → L60) (d : ℍ → ℂ) (hd : ∀ τ, d τ ≠ 0)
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
    LinearIndependent ℂ (fun a : Fin 18 => r (pairs a).1 * r (pairs a).2) := by
  apply lift_independence _ products_independent _ (fun τ => denom τ ^ 2)
    (fun τ => pow_ne_zero 2 (denom_ne_zero τ))
  intro a τ
  rw [mul_apply_of_eq_coe (r_apply (pairs a).1 τ) (r_apply (pairs a).2 τ)]
  refine congrArg ((↑) : ℂ → OnePoint ℂ) ?_
  change _ = y (pairs a).1 τ * y (pairs a).2 τ / denom τ ^ 2
  ring

private theorem ext_interior {F G : L60} (he : ∀ τ : ℍ, F (pt τ) = G (pt τ)) : F = G := by
  apply MeromorphicFunction.ext
  apply congrFun (F.continuous.ext_on dense_range_ofQuotient G.continuous _)
  rintro _ ⟨p, rfl⟩
  exact Quotient.inductionOn p he

/-! ### Evaluating polynomial expressions in the `rᵢ` on the interior -/

/-- `F` takes the finite value `v τ` at the image of every `τ ∈ ℍ`. -/
private def HasVal (F : L60) (v : ℍ → ℂ) : Prop := ∀ τ, F (pt τ) = ((v τ : ℂ) : OnePoint ℂ)

private theorem HasVal.add {F F' : L60} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F + F') (v + v') := fun τ ↦ add_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.sub {F F' : L60} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F - F') (v - v') := fun τ ↦ sub_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.neg {F : L60} {v : ℍ → ℂ} (h : HasVal F v) : HasVal (-F) (-v) :=
  fun τ ↦ neg_apply_of_eq_coe (h τ)

private theorem HasVal.mul {F F' : L60} {v v' : ℍ → ℂ} (h : HasVal F v) (h' : HasVal F' v') :
    HasVal (F * F') (v * v') := fun τ ↦ mul_apply_of_eq_coe (h τ) (h' τ)

private theorem HasVal.pow {F : L60} {v : ℍ → ℂ} (h : HasVal F v) (n : ℕ) :
    HasVal (F ^ n) (v ^ n) := fun τ ↦ pow_apply_of_eq_coe (h τ) n

private theorem HasVal.ofNat (n : ℕ) [n.AtLeastTwo] :
    HasVal (OfNat.ofNat n : L60) (fun _ ↦ (OfNat.ofNat n : ℂ)) := fun τ ↦ by
  rw [show (OfNat.ofNat n : L60) = algebraMap ℂ L60 (OfNat.ofNat n) from (map_ofNat _ n).symm]
  exact congrFun (MeromorphicFunction.coe_algebraMap (OfNat.ofNat n : ℂ)) (pt τ)

private theorem HasVal.r (i : Fin 7) : HasVal (r i) (fun τ ↦ y i τ / denom τ) :=
  r_apply i

private theorem HasVal.eq_zero {F : L60} {v : ℍ → ℂ} (h : HasVal F v) (hv : ∀ τ, v τ = 0) :
    F = 0 := by
  apply ext_interior
  intro τ
  rw [h τ, hv τ]
  exact (congrFun (MeromorphicFunction.coe_algebraMap (0 : ℂ)) (pt τ)).symm.trans
    (by rw [map_zero])

/-- Splits `HasVal P ?v`, for `P` a polynomial expression in the `rᵢ`, into its atoms. -/
local macro "hasval" : tactic =>
  `(tactic| repeat' first | with_reducible apply HasVal.sub | with_reducible apply HasVal.add |
      with_reducible apply HasVal.neg | with_reducible apply HasVal.pow |
      with_reducible apply HasVal.mul | with_reducible apply HasVal.ofNat |
      with_reducible apply HasVal.r)

/-! ### The ten quadrics -/

/-- **The quadric `Q₀`:** `−r₁² + r₀r₂ + r₃r₅ − r₂r₆ − r₄r₆ + r₆² = 0`. -/
theorem r_Q0 :
    -r 1 ^ 2 + r 0 * r 2 + r 3 * r 5 - r 2 * r 6 - r 4 * r 6 + r 6 ^ 2 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q0 τ

/-- **The quadric `Q₁`:** `−r₁r₂ + r₀r₃ + r₁r₆ − 2r₃r₆ = 0`. -/
theorem r_Q1 :
    -r 1 * r 2 + r 0 * r 3 + r 1 * r 6 - 2 * r 3 * r 6 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q1 τ

/-- **The quadric `Q₂`:** `−r₂² + r₀r₄ − r₃r₅ + r₅² + r₂r₆ − r₄r₆ − 2r₆² = 0`. -/
theorem r_Q2 :
    -r 2 ^ 2 + r 0 * r 4 - r 3 * r 5 + r 5 ^ 2 + r 2 * r 6 - r 4 * r 6 - 2 * r 6 ^ 2 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q2 τ

/-- **The quadric `Q₃`:** `−r₂r₃ − r₃r₄ + r₀r₅ − 2r₅r₆ = 0`. -/
theorem r_Q3 :
    -r 2 * r 3 - r 3 * r 4 + r 0 * r 5 - 2 * r 5 * r 6 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q3 τ

/-- **The quadric `Q₄`:** `−r₃² + r₀r₆ + r₂r₆ − r₄r₆ − r₆² = 0`. -/
theorem r_Q4 :
    -r 3 ^ 2 + r 0 * r 6 + r 2 * r 6 - r 4 * r 6 - r 6 ^ 2 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q4 τ

/-- **The quadric `Q₅`:** `−r₂² + r₁r₃ − r₃r₅ + 2r₂r₆ − r₆² = 0`. -/
theorem r_Q5 :
    -r 2 ^ 2 + r 1 * r 3 - r 3 * r 5 + 2 * r 2 * r 6 - r 6 ^ 2 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q5 τ

/-- **The quadric `Q₆`:** `−r₂r₃ + r₁r₄ − r₃r₄ + r₁r₆ = 0`. -/
theorem r_Q6 :
    -r 2 * r 3 + r 1 * r 4 - r 3 * r 4 + r 1 * r 6 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q6 τ

/-- **The quadric `Q₇`:** `−r₃² + r₁r₅ − r₃r₅ = 0`. -/
theorem r_Q7 :
    -r 3 ^ 2 + r 1 * r 5 - r 3 * r 5 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q7 τ

/-- **The quadric `Q₈`:** `−r₃² + r₂r₄ − r₃r₅ + r₅² + r₂r₆ − r₄r₆ − r₆² = 0`. -/
theorem r_Q8 :
    -r 3 ^ 2 + r 2 * r 4 - r 3 * r 5 + r 5 ^ 2 + r 2 * r 6 - r 4 * r 6 - r 6 ^ 2 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply, Pi.pow_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q8 τ

/-- **The quadric `Q₉`:** `−r₃r₄ + r₂r₅ − r₃r₆ − r₅r₆ = 0`. -/
theorem r_Q9 :
    -r 3 * r 4 + r 2 * r 5 - r 3 * r 6 - r 5 * r 6 = 0 := by
  apply HasVal.eq_zero
  · hasval
  · intro τ
    simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.mul_apply]
    linear_combination (denom τ ^ 2)⁻¹ * y_Q9 τ

theorem ratio_denom : ratio denom = 1 := by
  apply MeromorphicFunction.ext
  apply congrFun ((ratio denom).continuous.ext_on dense_range_ofQuotient (1 : L60).continuous _)
  rintro _ ⟨p, rfl⟩
  refine Quotient.inductionOn p (fun τ => ?_)
  simp [ratio_apply_ofQuotient, denom_ne_zero]

/-- `y₁ − y₃ − y₅ = e₅`, the denominator. -/
theorem y_norm_eq_denom : y 1 - y 3 - y 5 = denom := by
  ext τ
  rw [_root_.sub_apply, _root_.sub_apply]
  exact y_norm τ

/-- **The normalization** `r₁ − r₃ − r₅ = 1`, since `y₁ − y₃ − y₅ = e₅` is the denominator. -/
theorem r_norm : r 1 - r 3 - r 5 = 1 := by
  rw [← ratio_denom, ← y_norm_eq_denom]
  change ratioLinear (y 1) - ratioLinear (y 3) - ratioLinear (y 5) =
    ratioLinear (y 1 - y 3 - y 5)
  rw [map_sub, map_sub]

end
end Paper60.OpusBases.X60

#print axioms Paper60.OpusBases.X60.r_mem
#print axioms Paper60.OpusBases.X60.poles_degree
#print axioms Paper60.OpusBases.X60.poles_nonneg
#print axioms Paper60.OpusBases.X60.r_independent
#print axioms Paper60.OpusBases.X60.products_r_independent
#print axioms Paper60.OpusBases.X60.r_Q0
#print axioms Paper60.OpusBases.X60.r_Q1
#print axioms Paper60.OpusBases.X60.r_Q2
#print axioms Paper60.OpusBases.X60.r_Q3
#print axioms Paper60.OpusBases.X60.r_Q4
#print axioms Paper60.OpusBases.X60.r_Q5
#print axioms Paper60.OpusBases.X60.r_Q6
#print axioms Paper60.OpusBases.X60.r_Q7
#print axioms Paper60.OpusBases.X60.r_Q8
#print axioms Paper60.OpusBases.X60.r_Q9
#print axioms Paper60.OpusBases.X60.r_norm
