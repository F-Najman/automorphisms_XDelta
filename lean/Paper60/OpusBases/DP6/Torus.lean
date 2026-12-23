import Paper60.OpusBases.DP6.Basic

/-! # Points of the cone over the surface

* `torus_param`: a common zero `x` of the binomials with `x₀ ≠ 0` is `x₀ · tv(s, t)`, a point of
  the torus `tv(s, t) = (t^(wt i))ᵢ` with `s = x₁/x₀`, `t = x₃/x₀` nonzero.
* `boundary_eqs`: a common zero with `x₀ = 0` has `xᵢ xⱼ = 0` for any two vertices that are not
  adjacent on the hexagon.
* `gamma_euler`: if `x` is a common zero of the binomials and `E = Σ cₗ Bₗ + γ C` satisfies
  `E x = 0`, then `γ · (Dₖ x)·(C x) = 0` for both weight fields (pair `E x` with `Dₖ x`, which is
  tangent to the surface).
-/

namespace Paper60.OpusBases.DP6

open Matrix Finset

/-- The torus point with coordinates `t^(wt i)`, `t = (s, t)`. -/
noncomputable def tv (s t : ℂ) : Fin 7 → ℂ := ![1, s, s * t, t, s⁻¹, s⁻¹ * t⁻¹, t⁻¹]

theorem torus_param {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (h0 : x 0 ≠ 0) :
    x 1 / x 0 ≠ 0 ∧ x 3 / x 0 ≠ 0 ∧ x = x 0 • tv (x 1 / x 0) (x 3 / x 0) := by
  obtain ⟨e0, e1, e2, e3, -, -, -, -, -⟩ := binom_eqs hB
  have hsq : x 0 ^ 2 ≠ 0 := pow_ne_zero 2 h0
  have h1 : x 1 ≠ 0 := fun h => hsq (by rw [← e0, h, zero_mul])
  have h2 : x 2 ≠ 0 := fun h => hsq (by rw [← e1, h, zero_mul])
  have h3 : x 3 ≠ 0 := fun h => hsq (by rw [← e2, h, zero_mul])
  refine ⟨div_ne_zero h1 h0, div_ne_zero h3 h0, ?_⟩
  funext i
  fin_cases i
  · simp [tv]
  · simp only [tv, Pi.smul_apply, smul_eq_mul]
    simp
    field_simp
  · simp only [tv, Pi.smul_apply, smul_eq_mul]
    simp
    field_simp
    linear_combination -e3
  · simp only [tv, Pi.smul_apply, smul_eq_mul]
    simp
    field_simp
  · simp only [tv, Pi.smul_apply, smul_eq_mul]
    simp
    field_simp
    linear_combination e0
  · simp only [tv, Pi.smul_apply, smul_eq_mul]
    simp
    field_simp
    linear_combination x 0 * e1 + x 5 * e3
  · simp only [tv, Pi.smul_apply, smul_eq_mul]
    simp
    field_simp
    linear_combination e2

/-- At a common zero of the binomials on the boundary `x₀ = 0`, non-adjacent vertices do not
both carry nonzero coordinates. -/
theorem boundary_eqs {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (h0 : x 0 = 0) :
    x 1 * x 4 = 0 ∧ x 2 * x 5 = 0 ∧ x 3 * x 6 = 0 ∧ x 1 * x 3 = 0 ∧ x 2 * x 4 = 0 ∧
      x 3 * x 5 = 0 ∧ x 4 * x 6 = 0 ∧ x 1 * x 5 = 0 ∧ x 2 * x 6 = 0 := by
  obtain ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩ := binom_eqs hB
  simp only [h0, zero_mul, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at *
  exact ⟨e0, e1, e2, e3, e4, e5, e6, e7, e8⟩

/-- **Pairing with the weight fields.** -/
theorem gamma_euler {x : Fin 7 → ℂ} (hB : ∀ l, qf (B l) x = 0) (c : Fin 9 → ℂ) (γ : ℂ)
    (C : Matrix (Fin 7) (Fin 7) ℂ) (hE : (∑ l, c l • B l + γ • C) *ᵥ x = 0) :
    γ * ((D1 *ᵥ x) ⬝ᵥ (C *ᵥ x)) = 0 ∧ γ * ((D2 *ᵥ x) ⬝ᵥ (C *ᵥ x)) = 0 := by
  have key : ∀ D : Matrix (Fin 7) (Fin 7) ℂ, (∀ l, (D *ᵥ x) ⬝ᵥ (B l *ᵥ x) = 0) →
      γ * ((D *ᵥ x) ⬝ᵥ (C *ᵥ x)) = 0 := by
    intro D hD
    have h := congrArg (fun v => (D *ᵥ x) ⬝ᵥ v) hE
    simp only [add_mulVec, sum_mulVec, smul_mulVec, dotProduct_add, dotProduct_sum,
      dotProduct_smul, hD, smul_eq_mul, mul_zero, Finset.sum_const_zero, zero_add,
      dotProduct_zero] at h
    exact h
  exact ⟨key D1 (euler1 hB), key D2 (euler2 hB)⟩

/-- The pairing at a multiple of a point. -/
theorem pair_smul (D C : Matrix (Fin 7) (Fin 7) ℂ) (a : ℂ) (v : Fin 7 → ℂ) :
    (D *ᵥ (a • v)) ⬝ᵥ (C *ᵥ (a • v)) = a ^ 2 * ((D *ᵥ v) ⬝ᵥ (C *ᵥ v)) := by
  simp only [mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
  ring

end Paper60.OpusBases.DP6
