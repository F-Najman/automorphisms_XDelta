import Paper60.OpusBases.X56.Net

/-! # The discriminant of the net of X₀(56)

`det (s₀H₁ + s₁H₂ + s₂H₃) = −4 s₀ s₁ s₂ Q(s)` with the smooth conic
`Q = 4s₀² + 8s₁² + 8s₂² − 11s₀s₁ − 11s₀s₂ + 12s₁s₂`. The conic contains no line
(`no_graph`, `no_vertical`), so the only lines in the discriminant curve are the coordinate
lines, and a projectivity preserving the discriminant is monomial (`row_shape`). The conic
then excludes every permutation moving the first coordinate and forces a scalar multiple of the
identity or of the swap of `s₁` and `s₂`. The certificates come from
`certificates/opusbases/x56/disc.sage`; Lean checks every identity by `linear_combination`.
-/

namespace Paper60.OpusBases.X56
open Matrix
set_option autoImplicit false

/-- The discriminant quintic divided by `−4`. -/
def form (a b c : ℂ) : ℂ :=
  a * b * c * (4*a^2 + 8*b^2 + 8*c^2 - 11*a*b - 11*a*c + 12*b*c)

set_option maxHeartbeats 1500000 in
theorem det_net (t : V3) : (net t).det = -4 * form (t 0) (t 1) (t 2) := by
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.det_succ_row_zero,
    Matrix.submatrix_apply, net, H₁, H₂, H₃]
  norm_num [Fin.succAbove, Fin.predAbove, form]
  ring

/-- The conic contains no line `s₂ = p s₀ + q s₁` other than `s₂ = 0`. -/
theorem no_graph (p q : ℂ) (h : ∀ x y : ℂ, form x y (p*x + q*y) = 0) : p = 0 ∧ q = 0 := by
  have e0 := h 1 0
  have e1 := h 0 1
  have e2 := h 1 1
  have e3 := h 1 (-1)
  have e4 := h 1 2
  have e5 := h 2 1
  unfold form at e0 e1 e2 e3 e4 e5
  have c1 : 8*q^3 + 12*q^2 + 8*q = 0 := by
    linear_combination (-1) * e0 + (-5/2) * e1 + (-1) * e2 + (1/9) * e3 + (1/9) * e4 + (1/18) * e5
  have c2 : 24*p*q^2 + 24*p*q - 11*q^2 + 8*p - 11*q = 0 := by
    linear_combination (5/2) * e0 + (3/2) * e2 + (-7/18) * e3 + (-1/18) * e4 + (-1/9) * e5
  have c3 : 24*p^2*q + 12*p^2 - 22*p*q - 11*p + 4*q = 0 := by
    linear_combination (5/2) * e1 + (3/2) * e2 + (7/18) * e3 + (-1/9) * e4 + (-1/18) * e5
  have c4 : 8*p^3 - 11*p^2 + 4*p = 0 := by
    linear_combination (-5/2) * e0 + (-1) * e1 + (-1) * e2 + (-1/9) * e3 + (1/18) * e4 +
      (1/9) * e5
  constructor
  · linear_combination (23/12*p*q + 23/12*p - 253/288*q - 253/288) * c1 +
      (-23/36*q^2 - 23/24*q - 7/36) * c2 + (-8/3*p*q - 8/3*p + 11/9*q + 11/9) * c3 +
      (8*q^2 + 12*q + 4) * c4
  · linear_combination (-23/11*p*q - 119/33*p + 23/24*q + 119/72) * c1 +
      (23/33*q^2 + 307/198*q + 46/99) * c2 + (32/11*p*q + 128/33*p - 4/3*q - 16/9) * c3 +
      (-96/11*q^2 - 16*q - 64/11) * c4

/-- A line through `(0, 0, 1)` in the discriminant curve is a coordinate line. -/
theorem no_vertical (α β : ℂ) (h : ∀ u : ℂ, form β (-α) u = 0) : α * β = 0 := by
  have f0 := h 1
  have f1 := h (-1)
  have f2 := h 2
  have f3 := h (-2)
  unfold form at f0 f1 f2 f3
  linear_combination ((-1/6) * f0 + (1/6) * f1 + (1/12) * f2 + (-1/12) * f3) / (-8)

private theorem form_zero_of {a b c : ℂ} (h : a = 0 ∨ b = 0 ∨ c = 0) : form a b c = 0 := by
  rcases h with h | h | h <;> simp [form, h]

/-- A linear form whose zero line lies in the discriminant curve is a multiple of a
coordinate. -/
theorem row_shape (α β γ : ℂ)
    (h : ∀ a b c : ℂ, α*a + β*b + γ*c = 0 → form a b c = 0) :
    (β = 0 ∧ γ = 0) ∨ (α = 0 ∧ γ = 0) ∨ (α = 0 ∧ β = 0) := by
  by_cases hγ : γ = 0
  · have hv := no_vertical α β fun u => h β (-α) u (by rw [hγ]; ring)
    rcases mul_eq_zero.mp hv with ha | hb
    · exact Or.inr (Or.inl ⟨ha, hγ⟩)
    · exact Or.inl ⟨hb, hγ⟩
  · obtain ⟨hp, hq⟩ := no_graph (-α/γ) (-β/γ) fun x y => h x y (-α/γ*x + -β/γ*y) (by
      field_simp
      ring)
    refine Or.inr (Or.inr ⟨?_, ?_⟩)
    · simpa [hγ] using hp
    · simpa [hγ] using hq

/-! ### The six permutations -/

section Perm
variable {X Y Z k : ℂ}

/-- The identity permutation: a scalar matrix. -/
theorem perm_id (hk : k ≠ 0) (h : ∀ a b c : ℂ, form (X*a) (Y*b) (Z*c) = k * form a b c) :
    X ≠ 0 ∧ X = Y ∧ X = Z := by
  have e0 := h 1 1 1
  have e1 := h 1 1 2
  have e2 := h 1 2 1
  have e3 := h 2 1 1
  have e4 := h 1 2 3
  have e5 := h 1 (-1) 1
  unfold form at e0 e1 e2 e3 e4 e5
  have ca2 : 4*X^3*Y*Z - 4*k = 0 := by
    linear_combination (-3/4) * e0 + (-1/4) * e1 + (-1/24) * e2 + (1/4) * e3 + (1/24) * e4 +
      (-1/12) * e5
  have cab : -11*X^2*Y^2*Z + 11*k = 0 := by
    linear_combination (-17/4) * e0 + (5/4) * e1 + (5/8) * e2 + (1/4) * e3 + (-1/8) * e4 +
      (3/4) * e5
  have cac : -11*X^2*Y*Z^2 + 11*k = 0 := by
    linear_combination (11/2) * e0 + (-1/2) * e1 + (-1/2) * e2 + (-1/2) * e3 + (-1/2) * e5
  have hX : X ≠ 0 := by
    rintro rfl
    exact hk (by linear_combination -ca2 / 4)
  have t1 : X * k * (X - Y) = 0 := by
    linear_combination (1/4*X*Z) * ca2 + (1/11*X*Z) * cab + (1/11*X^2 - 1/11*X*Y) * cac
  have t2 : X * k * (X - Z) = 0 := by
    linear_combination (1/4*X*Z) * ca2 + (1/11*X^2) * cac
  refine ⟨hX, ?_, ?_⟩
  · exact sub_eq_zero.mp ((mul_eq_zero.mp t1).resolve_left (mul_ne_zero hX hk))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp t2).resolve_left (mul_ne_zero hX hk))

/-- The swap of the last two coordinates: a multiple of that swap. -/
theorem perm_swap (hk : k ≠ 0) (h : ∀ a b c : ℂ, form (X*a) (Y*c) (Z*b) = k * form a b c) :
    X ≠ 0 ∧ X = Y ∧ X = Z := by
  have e0 := h 1 1 1
  have e1 := h 1 1 2
  have e2 := h 1 2 1
  have e3 := h 2 1 1
  have e4 := h 1 2 3
  have e5 := h 1 (-1) 1
  unfold form at e0 e1 e2 e3 e4 e5
  have ca2 : 4*X^3*Y*Z - 4*k = 0 := by
    linear_combination (-3/4) * e0 + (-1/4) * e1 + (-1/24) * e2 + (1/4) * e3 + (1/24) * e4 +
      (-1/12) * e5
  have cab : -11*X^2*Y*Z^2 + 11*k = 0 := by
    linear_combination (-17/4) * e0 + (5/4) * e1 + (5/8) * e2 + (1/4) * e3 + (-1/8) * e4 +
      (3/4) * e5
  have cac : -11*X^2*Y^2*Z + 11*k = 0 := by
    linear_combination (11/2) * e0 + (-1/2) * e1 + (-1/2) * e2 + (-1/2) * e3 + (-1/2) * e5
  have hX : X ≠ 0 := by
    rintro rfl
    exact hk (by linear_combination -ca2 / 4)
  have t1 : X * k * (X - Y) = 0 := by
    linear_combination (1/4*X*Z) * ca2 + (1/11*X^2 - 1/11*X*Y) * cab + (1/11*X*Z) * cac
  have t2 : X * k * (X - Z) = 0 := by
    linear_combination (1/4*X*Z) * ca2 + (1/11*X^2) * cab
  refine ⟨hX, ?_, ?_⟩
  · exact sub_eq_zero.mp ((mul_eq_zero.mp t1).resolve_left (mul_ne_zero hX hk))
  · exact sub_eq_zero.mp ((mul_eq_zero.mp t2).resolve_left (mul_ne_zero hX hk))

theorem perm_01 (hk : k ≠ 0) (h : ∀ a b c : ℂ, form (X*b) (Y*a) (Z*c) = k * form a b c) :
    False := by
  have e0 := h 1 1 1
  have e1 := h 1 1 2
  have e2 := h 1 2 1
  have e3 := h 2 1 1
  have e4 := h 1 2 3
  have e5 := h 1 (-1) 1
  unfold form at e0 e1 e2 e3 e4 e5
  have ca2 : 8*X*Y^3*Z - 4*k = 0 := by
    linear_combination (-3/4) * e0 + (-1/4) * e1 + (-1/24) * e2 + (1/4) * e3 + (1/24) * e4 +
      (-1/12) * e5
  have cc2 : 8*X*Y*Z^3 - 8*k = 0 := by
    linear_combination (-15/4) * e0 + (3/4) * e1 + (3/8) * e2 + (1/4) * e3 + (-1/24) * e4 +
      (1/4) * e5
  have cab : -11*X^2*Y^2*Z + 11*k = 0 := by
    linear_combination (-17/4) * e0 + (5/4) * e1 + (5/8) * e2 + (1/4) * e3 + (-1/8) * e4 +
      (3/4) * e5
  have cac : 12*X*Y^2*Z^2 + 11*k = 0 := by
    linear_combination (11/2) * e0 + (-1/2) * e1 + (-1/2) * e2 + (-1/2) * e3 + (-1/2) * e5
  have cbc : -11*X^2*Y*Z^2 - 12*k = 0 := by
    linear_combination (19/4) * e0 + (-5/4) * e1 + (-5/8) * e2 + (-1/4) * e3 + (1/8) * e4 +
      (-1/4) * e5
  have hk2 : k^2 = 0 := by
    linear_combination (-33/98*X*Z^4) * ca2 + (-1/8*k) * cc2 + (-6/49*X*Z^4) * cab +
      (11/49*X*Y*Z^3) * cac + (6/49*X*Y*Z^3) * cbc
  exact hk (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hk2)

theorem perm_02 (hk : k ≠ 0) (h : ∀ a b c : ℂ, form (X*c) (Y*b) (Z*a) = k * form a b c) :
    False := by
  have e0 := h 1 1 1
  have e1 := h 1 1 2
  have e2 := h 1 2 1
  have e3 := h 2 1 1
  have e4 := h 1 2 3
  have e5 := h 1 (-1) 1
  unfold form at e0 e1 e2 e3 e4 e5
  have ca2 : 8*X*Y*Z^3 - 4*k = 0 := by
    linear_combination (-3/4) * e0 + (-1/4) * e1 + (-1/24) * e2 + (1/4) * e3 + (1/24) * e4 +
      (-1/12) * e5
  have cab : 12*X*Y^2*Z^2 + 11*k = 0 := by
    linear_combination (-17/4) * e0 + (5/4) * e1 + (5/8) * e2 + (1/4) * e3 + (-1/8) * e4 +
      (3/4) * e5
  have cac : -11*X^2*Y*Z^2 + 11*k = 0 := by
    linear_combination (11/2) * e0 + (-1/2) * e1 + (-1/2) * e2 + (-1/2) * e3 + (-1/2) * e5
  have cbc : -11*X^2*Y^2*Z - 12*k = 0 := by
    linear_combination (19/4) * e0 + (-5/4) * e1 + (-5/8) * e2 + (-1/4) * e3 + (1/8) * e4 +
      (-1/4) * e5
  have hk2 : k^2 = 0 := by
    linear_combination (36/49*X*Y*Z^3 - 1/4*k) * ca2 + (-24/49*X*Z^4) * cab +
      (22/49*X*Y*Z^3) * cac + (-22/49*X*Z^4) * cbc
  exact hk (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hk2)

theorem perm_012 (hk : k ≠ 0) (h : ∀ a b c : ℂ, form (X*b) (Y*c) (Z*a) = k * form a b c) :
    False := by
  have e0 := h 1 1 1
  have e1 := h 1 1 2
  have e2 := h 1 2 1
  have e3 := h 2 1 1
  have e4 := h 1 2 3
  have e5 := h 1 (-1) 1
  unfold form at e0 e1 e2 e3 e4 e5
  have ca2 : 8*X*Y*Z^3 - 4*k = 0 := by
    linear_combination (-3/4) * e0 + (-1/4) * e1 + (-1/24) * e2 + (1/4) * e3 + (1/24) * e4 +
      (-1/12) * e5
  have cab : -11*X^2*Y*Z^2 + 11*k = 0 := by
    linear_combination (-17/4) * e0 + (5/4) * e1 + (5/8) * e2 + (1/4) * e3 + (-1/8) * e4 +
      (3/4) * e5
  have cac : 12*X*Y^2*Z^2 + 11*k = 0 := by
    linear_combination (11/2) * e0 + (-1/2) * e1 + (-1/2) * e2 + (-1/2) * e3 + (-1/2) * e5
  have cbc : -11*X^2*Y^2*Z - 12*k = 0 := by
    linear_combination (19/4) * e0 + (-5/4) * e1 + (-5/8) * e2 + (-1/4) * e3 + (1/8) * e4 +
      (-1/4) * e5
  have hk2 : k^2 = 0 := by
    linear_combination (36/49*X*Y*Z^3 - 1/4*k) * ca2 + (22/49*X*Y*Z^3) * cab +
      (-24/49*X*Z^4) * cac + (-22/49*X*Z^4) * cbc
  exact hk (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hk2)

theorem perm_021 (hk : k ≠ 0) (h : ∀ a b c : ℂ, form (X*c) (Y*a) (Z*b) = k * form a b c) :
    False := by
  have e0 := h 1 1 1
  have e1 := h 1 1 2
  have e2 := h 1 2 1
  have e3 := h 2 1 1
  have e4 := h 1 2 3
  have e5 := h 1 (-1) 1
  unfold form at e0 e1 e2 e3 e4 e5
  have ca2 : 8*X*Y^3*Z - 4*k = 0 := by
    linear_combination (-3/4) * e0 + (-1/4) * e1 + (-1/24) * e2 + (1/4) * e3 + (1/24) * e4 +
      (-1/12) * e5
  have cb2 : 8*X*Y*Z^3 - 8*k = 0 := by
    linear_combination (-1/2) * e0 + (1/6) * e2 + (-1/6) * e5
  have cab : 12*X*Y^2*Z^2 + 11*k = 0 := by
    linear_combination (-17/4) * e0 + (5/4) * e1 + (5/8) * e2 + (1/4) * e3 + (-1/8) * e4 +
      (3/4) * e5
  have cac : -11*X^2*Y^2*Z + 11*k = 0 := by
    linear_combination (11/2) * e0 + (-1/2) * e1 + (-1/2) * e2 + (-1/2) * e3 + (-1/2) * e5
  have cbc : -11*X^2*Y*Z^2 - 12*k = 0 := by
    linear_combination (19/4) * e0 + (-5/4) * e1 + (-5/8) * e2 + (-1/4) * e3 + (1/8) * e4 +
      (-1/4) * e5
  have hk2 : k^2 = 0 := by
    linear_combination (-33/98*X*Z^4) * ca2 + (-1/8*k) * cb2 + (11/49*X*Y*Z^3) * cab +
      (-6/49*X*Z^4) * cac + (6/49*X*Y*Z^3) * cbc
  exact hk (pow_eq_zero_iff (n := 2) (by norm_num) |>.mp hk2)

end Perm

/-! ### Classification -/

/-- The swap of the last two parameters. -/
def P12 : M3 := !![1,0,0; 0,0,1; 0,1,0]

noncomputable def discLabel (B : M3) : Bool := by classical exact decide (B 1 1 = 0)

section Cases
variable {B : M3} {k : ℂ} (hk : k ≠ 0)
  (he : ∀ a b c : ℂ, form (B 0 0 * a + B 0 1 * b + B 0 2 * c)
    (B 1 0 * a + B 1 1 * b + B 1 2 * c) (B 2 0 * a + B 2 1 * b + B 2 2 * c) = k * form a b c)
include hk he

/-- The shape claimed by `classify`. -/
abbrev Shape (B : M3) : Prop := B 0 0 ≠ 0 ∧ B = B 0 0 • (if discLabel B then P12 else 1)

private theorem case_id (a1 : B 0 1 = 0) (a2 : B 0 2 = 0) (b1 : B 1 0 = 0) (b2 : B 1 2 = 0)
    (c1 : B 2 0 = 0) (c2 : B 2 1 = 0) : Shape B := by
  simp only [a1, a2, b1, b2, c1, c2, zero_mul, add_zero, zero_add] at he
  obtain ⟨hx, e1, e2⟩ := perm_id hk he
  have hl : discLabel B = false := by simp [discLabel, ← e1, hx]
  refine ⟨hx, ?_⟩
  rw [hl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [a1, a2, b1, b2, c1, c2, ← e1, ← e2]

private theorem case_swap (a1 : B 0 1 = 0) (a2 : B 0 2 = 0) (b1 : B 1 0 = 0) (b2 : B 1 1 = 0)
    (c1 : B 2 0 = 0) (c2 : B 2 2 = 0) : Shape B := by
  simp only [a1, a2, b1, b2, c1, c2, zero_mul, add_zero, zero_add] at he
  obtain ⟨hx, e1, e2⟩ := perm_swap hk he
  have hl : discLabel B = true := by simp [discLabel, b2]
  refine ⟨hx, ?_⟩
  rw [hl]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [P12, a1, a2, b1, b2, c1, c2, ← e1, ← e2]

private theorem case_01 (a1 : B 0 0 = 0) (a2 : B 0 2 = 0) (b1 : B 1 1 = 0) (b2 : B 1 2 = 0)
    (c1 : B 2 0 = 0) (c2 : B 2 1 = 0) : Shape B := by
  simp only [a1, a2, b1, b2, c1, c2, zero_mul, add_zero, zero_add] at he
  exact (perm_01 hk he).elim

private theorem case_02 (a1 : B 0 0 = 0) (a2 : B 0 1 = 0) (b1 : B 1 0 = 0) (b2 : B 1 2 = 0)
    (c1 : B 2 1 = 0) (c2 : B 2 2 = 0) : Shape B := by
  simp only [a1, a2, b1, b2, c1, c2, zero_mul, add_zero, zero_add] at he
  exact (perm_02 hk he).elim

private theorem case_012 (a1 : B 0 0 = 0) (a2 : B 0 2 = 0) (b1 : B 1 0 = 0) (b2 : B 1 1 = 0)
    (c1 : B 2 1 = 0) (c2 : B 2 2 = 0) : Shape B := by
  simp only [a1, a2, b1, b2, c1, c2, zero_mul, add_zero, zero_add] at he
  exact (perm_012 hk he).elim

private theorem case_021 (a1 : B 0 0 = 0) (a2 : B 0 1 = 0) (b1 : B 1 1 = 0) (b2 : B 1 2 = 0)
    (c1 : B 2 0 = 0) (c2 : B 2 2 = 0) : Shape B := by
  simp only [a1, a2, b1, b2, c1, c2, zero_mul, add_zero, zero_add] at he
  exact (perm_021 hk he).elim

end Cases

set_option maxHeartbeats 1000000 in
private theorem classify {B : M3} (hb : B.det ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det) : Shape B := by
  obtain ⟨k, hk, h⟩ := h
  have he (a b c : ℂ) : form (B 0 0 * a + B 0 1 * b + B 0 2 * c) (B 1 0 * a + B 1 1 * b + B 1 2 * c)
      (B 2 0 * a + B 2 1 * b + B 2 2 * c) = k * form a b c := by
    have e := h ![a, b, c]
    rw [det_net, det_net] at e
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons] at e
    linear_combination e / (-4)
  have hz (a b c : ℂ) (X Y Z : ℂ) (hX : X = 0 ∨ Y = 0 ∨ Z = 0)
      (e : form X Y Z = k * form a b c) : form a b c = 0 := by
    rw [form_zero_of hX] at e
    exact (mul_eq_zero.mp e.symm).resolve_left hk
  have r0 := row_shape (B 0 0) (B 0 1) (B 0 2)
    (fun a b c hj => hz a b c _ _ _ (Or.inl hj) (he a b c))
  have r1 := row_shape (B 1 0) (B 1 1) (B 1 2)
    (fun a b c hj => hz a b c _ _ _ (Or.inr (Or.inl hj)) (he a b c))
  have r2 := row_shape (B 2 0) (B 2 1) (B 2 2)
    (fun a b c hj => hz a b c _ _ _ (Or.inr (Or.inr hj)) (he a b c))
  rcases r0 with ⟨a1, a2⟩ | ⟨a1, a2⟩ | ⟨a1, a2⟩ <;>
  rcases r1 with ⟨b1, b2⟩ | ⟨b1, b2⟩ | ⟨b1, b2⟩ <;>
  rcases r2 with ⟨c1, c2⟩ | ⟨c1, c2⟩ | ⟨c1, c2⟩ <;>
  first
  | exact case_id hk he a1 a2 b1 b2 c1 c2
  | exact case_swap hk he a1 a2 b1 b2 c1 c2
  | exact case_01 hk he a1 a2 b1 b2 c1 c2
  | exact case_02 hk he a1 a2 b1 b2 c1 c2
  | exact case_012 hk he a1 a2 b1 b2 c1 c2
  | exact case_021 hk he a1 a2 b1 b2 c1 c2
  | (exfalso; apply hb; rw [Matrix.det_fin_three, a1, a2, b1, b2, c1, c2]; ring1)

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

end Paper60.OpusBases.X56
