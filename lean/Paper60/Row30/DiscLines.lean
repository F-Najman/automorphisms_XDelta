import Paper60.Row30.DiscForm

/-! # The three lines of the discriminant

A plane contained in the zero locus of the homogeneous quintic in three variables
must be one of the coordinate planes. Apply this statement to each row of a
matrix preserving that quintic up to scale.
-/

namespace Paper60.Row30.Disc
open Matrix
set_option autoImplicit false

/-- Cancel a nonzero affine linear factor in a pointwise identity. -/
private theorem cancel_linear {a b : ℂ} (hab : a ≠ 0 ∨ b ≠ 0)
    {f : ℂ → ℂ} (hf : Continuous f) (h : ∀ t, (a + b * t) * f t = 0) :
    ∀ t, f t = 0 := by
  by_cases hb : b = 0
  · intro t
    exact (mul_eq_zero.mp (h t)).resolve_left (by simpa [hb] using hab.resolve_right (not_not.mpr hb))
  have he : f = fun _ => 0 := by
    apply Continuous.ext_on (dense_compl_singleton (-a / b)) hf continuous_const
    intro t ht
    apply (mul_eq_zero.mp (h t)).resolve_left
    intro hzero
    apply Set.mem_compl_singleton_iff.mp ht
    rw [eq_div_iff hb]
    linear_combination hzero
  simp [he]

/-- Completing the square rules out a linear parametrization of the conic
with first coordinate affine in the third and second coordinate one. -/
private theorem no_line (r s : ℂ) (h : ∀ t : ℂ, conic (r + s * t) 1 t = 0) :
    False := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h (-1)
  unfold conic at h₀ h₁ h₂
  have hr : (40 * r - 25) ^ 2 = -15 := by linear_combination 80 * h₀
  have hs : (40 * s - 25) ^ 2 = -15 := by
    linear_combination 40 * h₁ + 40 * h₂ - 80 * h₀
  have hrs : (40 * r - 25) * (40 * s - 25) = 65 := by
    linear_combination 20 * h₁ - 20 * h₂
  have : (4000 : ℂ) = 0 := by
    linear_combination (40 * s - 25) ^ 2 * hr - 15 * hs -
      ((40 * r - 25) * (40 * s - 25) + 65) * hrs
  norm_num at this

set_option maxHeartbeats 600000 in
private theorem coordinate_plane {a b c : ℂ}
    (h : ∀ x y z : ℂ, a * x + b * y + c * z = 0 → x * y * z * conic x y z = 0) :
    (b = 0 ∧ c = 0) ∨ (a = 0 ∧ c = 0) ∨ (a = 0 ∧ b = 0) := by
  by_cases ha : a = 0
  · by_cases hb : b = 0
    · exact Or.inr (Or.inr ⟨ha, hb⟩)
    by_cases hc : c = 0
    · exact Or.inr (Or.inl ⟨ha, hc⟩)
    have hq : ∀ t : ℂ, t ≠ 0 → conic t c (-b) = 0 := by
      intro t ht
      exact (mul_eq_zero.mp (h t c (-b) (by rw [ha]; ring))).resolve_left
        (mul_ne_zero (mul_ne_zero ht hc) (neg_ne_zero.mpr hb))
    have h₁ := hq 1 one_ne_zero
    have h₂ := hq 2 (by norm_num)
    have h₃ := hq 3 (by norm_num)
    unfold conic at h₁ h₂ h₃
    have : (40 : ℂ) = 0 := by linear_combination h₁ - 2 * h₂ + h₃
    norm_num at this
  left
  by_contra hn
  let r := -b / a
  let s := -c / a
  have hrs : r ≠ 0 ∨ s ≠ 0 := by
    by_contra! hzero
    apply hn
    simpa [r, s, div_eq_zero_iff, ha] using hzero
  apply no_line r s
  have hq : ∀ t : ℂ, t * conic (r + s * t) 1 t = 0 := by
    apply cancel_linear hrs (f := fun t => t * conic (r + s * t) 1 t) (by unfold conic; fun_prop)
    intro t
    have H := h (r + s * t) 1 t (by unfold r s; field_simp; ring)
    simpa only [mul_one, mul_assoc] using H
  apply cancel_linear (a := 0) (b := 1) (f := fun t => conic (r + s * t) 1 t)
    (Or.inr one_ne_zero) (by unfold conic; fun_prop)
  simpa only [zero_add, one_mul] using hq

/-- Each row has at most one nonzero entry. -/
theorem row_shape {M : M3} {k : ℂ} (hk : k ≠ 0)
    (h : ∀ t : V3, form (M *ᵥ t) = k * form t) (i : Fin 3) :
    (M i 1 = 0 ∧ M i 2 = 0) ∨ (M i 0 = 0 ∧ M i 2 = 0) ∨ (M i 0 = 0 ∧ M i 1 = 0) := by
  apply coordinate_plane
  intro x y z hv
  have hi : (M *ᵥ ![x, y, z]) i = 0 := by
    simp only [Matrix.mulVec, Matrix.vec3_dotProduct]
    exact hv
  have hzero : form (M *ᵥ ![x, y, z]) = 0 := by
    have indices : ∀ j : Fin 3, j = 0 ∨ j = 1 ∨ j = 2 := by decide
    rcases indices i with h₀ | h₁ | h₂ <;>
      subst i <;> simp only [form, hi, mul_zero, zero_mul]
  rw [h] at hzero
  exact (mul_eq_zero.mp hzero).resolve_left hk

set_option maxHeartbeats 1000000 in
/-- Invertibility forces the three nonzero entries to lie in distinct columns. -/
theorem monomial {M : M3} {k : ℂ} (hd : M.det ≠ 0) (hk : k ≠ 0)
    (h : ∀ t : V3, form (M *ᵥ t) = k * form t) :
    ∃ a b c : ℂ, a * b * c ≠ 0 ∧
      (M = !![a,0,0; 0,b,0; 0,0,c] ∨ M = !![a,0,0; 0,0,b; 0,c,0] ∨
       M = !![0,a,0; b,0,0; 0,0,c] ∨ M = !![0,a,0; 0,0,b; c,0,0] ∨
       M = !![0,0,a; b,0,0; 0,c,0] ∨ M = !![0,0,a; 0,b,0; c,0,0]) := by
  rcases row_shape hk h 0 with ⟨h₀, g₀⟩ | ⟨h₀, g₀⟩ | ⟨h₀, g₀⟩ <;>
    rcases row_shape hk h 1 with ⟨h₁, g₁⟩ | ⟨h₁, g₁⟩ | ⟨h₁, g₁⟩ <;>
    rcases row_shape hk h 2 with ⟨h₂, g₂⟩ | ⟨h₂, g₂⟩ | ⟨h₂, g₂⟩
  all_goals
    simp only [Matrix.det_fin_three, h₀, g₀, h₁, g₁, h₂, g₂,
      mul_zero, zero_mul, sub_zero, zero_sub, add_zero, zero_add, neg_ne_zero] at hd
  all_goals try exact (hd rfl).elim
  all_goals
    refine ⟨_, _, _, hd, ?_⟩
    have hm := Matrix.eta_fin_three M
    simp only [h₀, g₀, h₁, g₁, h₂, g₂] at hm
    repeat' first | exact hm | exact Or.inl hm | right

end Paper60.Row30.Disc
