import Paper60.Row33.Net

/-! # The two lines and the cubic in the level-33 discriminant -/

namespace Paper60.Row33
open Matrix
set_option autoImplicit false

def form (x y z : ℂ) : ℂ :=
  (11*x^2 + y^2) * (24*x^2*y + 3*x^2*z - 8*y^3 + 9*y^2*z - z^3)

set_option maxHeartbeats 1500000 in
theorem det_net (t : V3) : (net t).det = 6 * form (t 0) (t 1) (t 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, net, H₁, H₂, H₃]
  norm_num [Fin.succAbove, Fin.predAbove, form]
  ring

/-- Neither of the line components can be a graph over the first two coordinates. -/
private theorem no_graph (a b : ℂ) (h : ∀ x y, form x y (a*x + b*y) = 0) : False := by
  have ha := h 1 0
  have hb := h 0 1
  have hp := h 1 1
  have hn := h (-1) 1
  unfold form at *
  have ha' : a * (3-a^2) = 0 := by linear_combination ha/11
  have hb' : -8 + 9*b - b^3 = 0 := by linear_combination hb
  have he : 8 + b - a^2*b = 0 := by linear_combination hp/72 + hn/72 - hb/3
  rcases mul_eq_zero.mp ha' with h0 | h3
  · have e : b = -8 := by rw [h0] at he; linear_combination he
    norm_num [e] at hb'
  · have e : b = 4 := by linear_combination (b*h3 - he)/2
    norm_num [e] at hb'

private theorem line_axis (B : M3) (r : ℂ) (hr : r^2 = -11)
    (k : ℂ) (hk : k ≠ 0)
    (h : ∀ t : V3, form ((B *ᵥ t) 0) ((B *ᵥ t) 1) ((B *ᵥ t) 2) =
      k * form (t 0) (t 1) (t 2)) : B 1 2 = r * B 0 2 := by
  by_contra hn
  have hd := sub_ne_zero.mpr hn
  apply no_graph ((r * B 0 0 - B 1 0) / (B 1 2 - r * B 0 2))
    ((r * B 0 1 - B 1 1) / (B 1 2 - r * B 0 2))
  intro x y
  let t : V3 := ![x, y, (r * B 0 0 - B 1 0) / (B 1 2 - r * B 0 2) * x +
    (r * B 0 1 - B 1 1) / (B 1 2 - r * B 0 2) * y]
  have he : (B *ᵥ t) 1 = r * (B *ᵥ t) 0 := by
    simp [mulVec, dotProduct, Fin.sum_univ_succ, t]
    field_simp
    ring
  change form (t 0) (t 1) (t 2) = 0
  apply (mul_eq_zero.mp (show k * form (t 0) (t 1) (t 2) = 0 from ?_)).resolve_left hk
  rw [← h, form, he, mul_pow, hr]
  ring

/-- Compare the four coefficients in the direction of the intersection point. -/
private theorem vertical {X Y Z d x y k : ℂ} (hk : k ≠ 0) (hd : d ≠ 0)
    (hq : 11*x^2 + y^2 ≠ 0)
    (h : ∀ t, form X Y (Z + d*t) = k * form x y t) :
    (11*X^2 + Y^2)*d^3 = k*(11*x^2 + y^2) ∧ Z = 0 ∧
    X^2 + 3*Y^2 = d^2 * (x^2 + 3*y^2) ∧
    Y * (3*X^2 - Y^2) = d^3*y*(3*x^2 - y^2) := by
  have e₀ := h 0
  have e₁ := h 1
  have e₂ := h (-1)
  have e₃ := h 2
  unfold form at e₀ e₁ e₂ e₃
  have h₃ : (11*X^2 + Y^2)*d^3 = k*(11*x^2 + y^2) := by
    linear_combination (-e₃ + 3*e₁ - 3*e₀ + e₂)/6
  have hq' : 11*X^2 + Y^2 ≠ 0 :=
    left_ne_zero_of_mul (h₃.symm ▸ mul_ne_zero hk hq : (11*X^2 + Y^2)*d^3 ≠ 0)
  have hz : Z = 0 := by
    apply (mul_eq_zero.mp (show ((11*X^2 + Y^2)*d^2)*Z = 0 from ?_)).resolve_left
      (mul_ne_zero hq' (pow_ne_zero _ hd))
    linear_combination (-e₁ - e₂ + 2*e₀)/6
  refine ⟨h₃, hz, ?_, ?_⟩ <;> subst Z
  · apply mul_left_cancel₀ (mul_ne_zero hq' hd)
    linear_combination (e₁-e₂)/6 + (1/3 - x^2 - 3*y^2)*h₃
  · apply mul_left_cancel₀ hq'
    linear_combination e₀/8 - y*(3*x^2 - y^2)*h₃

private theorem binary {a b c e d u v k : ℂ} (hk : k ≠ 0) (hd : d ≠ 0)
    (h : ∀ x y t, form (a*x + b*y) (c*x + e*y) (u*x + v*y + d*t) = k * form x y t) :
    u = 0 ∧ v = 0 ∧ c = 0 ∧ b = 0 ∧ e = d ∧ (a = d ∨ a = -d) := by
  have h₁ := vertical hk hd (by norm_num) (h 1 0)
  have h₂ := vertical hk hd (by norm_num) (h 0 1)
  have h₃ := vertical hk hd (by norm_num) (h 1 1)
  norm_num at h₁ h₂ h₃
  obtain ⟨q₁, hu, p₁, r₁⟩ := h₁
  obtain ⟨q₂, hv, p₂, r₂⟩ := h₂
  obtain ⟨q₃, _, p₃, _⟩ := h₃
  have ho : 11*a*b + c*e = 0 := by
    apply mul_right_cancel₀ (pow_ne_zero 3 hd)
    linear_combination (q₃-q₁-q₂)/2
  have hp : a*b + 3*c*e = 0 := by linear_combination (p₃-p₁-p₂)/2
  have hab : a*b = 0 := by linear_combination (3*ho - hp)/32
  have hce : c*e = 0 := by linear_combination (11*hp-ho)/32
  have he : e ≠ 0 := by
    intro he
    subst e
    simp [hd] at r₂
  have hc := (mul_eq_zero.mp hce).resolve_right he
  subst c
  have ha : a^2 = d^2 := by linear_combination p₁
  have hb := (mul_eq_zero.mp hab).resolve_left (show a ≠ 0 by
    intro ha0; exact pow_ne_zero 2 hd (by rw [← ha,ha0]; norm_num))
  subst b
  have he' : e^2 = d^2 := by linear_combination p₂/3
  have hed : e = d := by
    apply mul_right_cancel₀ (pow_ne_zero 2 hd)
    linear_combination -r₂ - e*he'
  exact ⟨hu, hv, rfl, rfl, hed, sq_eq_sq_iff_eq_or_eq_neg.mp ha⟩

noncomputable def discLabel (B : M3) : Bool := by classical exact decide (B 0 0 = B 2 2)

private theorem classify {B : M3} (hb : B.det ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det) :
    B 2 2 ≠ 0 ∧ B = B 2 2 •
      !![if discLabel B then (1:ℂ) else -1,0,0; 0,1,0; 0,0,1] := by
  obtain ⟨k,hk,h⟩ := h
  have he (t : V3) : form ((B *ᵥ t) 0) ((B *ᵥ t) 1) ((B *ᵥ t) 2) =
      k * form (t 0) (t 1) (t 2) := by
    have e := h t
    rw [det_net, det_net] at e
    linear_combination e / 6
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_pow_nat_eq (-11 : ℂ) (n := 2) (by decide)
  have h₁ := line_axis B r hr k hk he
  have h₂ := line_axis B (-r) (by simpa using hr) k hk he
  have hr0 : r ≠ 0 := by intro e; norm_num [e] at hr
  have h0 : B 0 2 = 0 := by
    apply mul_left_cancel₀ hr0
    linear_combination (h₂-h₁)/2
  have h1 : B 1 2 = 0 := by simp [h₁, h0]
  have hd : B 2 2 ≠ 0 := by
    intro hz
    exact hb (by simp [Matrix.det_fin_three, h0, h1, hz])
  have hv (x y z : ℂ) :
      form (B 0 0*x+B 0 1*y) (B 1 0*x+B 1 1*y) (B 2 0*x+B 2 1*y+B 2 2*z) =
        k * form x y z := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_succ, h0, h1, add_assoc] using he ![x,y,z]
  obtain ⟨hu,hw,hc,hb',he',ha⟩ := binary hk hd hv
  refine ⟨hd, ?_⟩
  have hsign : B 0 0 = B 2 2 * (if discLabel B then (1:ℂ) else -1) := by
    by_cases h : B 0 0 = B 2 2
    · simp [discLabel, h]
    · simp [discLabel, ha.resolve_left h]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h0,h1,hu,hw,hc,hb',he',hsign]

theorem discLabel_eq {B B' : M3} (hB : B.det ≠ 0) (hB' : B'.det ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det)
    (h' : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B' *ᵥ t)).det = c * (net t).det)
    (he : discLabel B = discLabel B') :
    ∃ u : ℂ, u ≠ 0 ∧ B = u • B' := by
  obtain ⟨ha, hm⟩ := classify hB h
  obtain ⟨hb, hn⟩ := classify hB' h'
  refine ⟨_, div_ne_zero ha hb, hm.trans ?_⟩
  rw [he]
  conv_rhs => rhs; rw [hn]
  rw [smul_smul, div_mul_cancel₀ _ hb]

end Paper60.Row33
