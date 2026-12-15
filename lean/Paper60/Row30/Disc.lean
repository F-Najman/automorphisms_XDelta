import Paper60.Row30.DiscLines

/-! # Projective stabilizer of the level 30 discriminant

The line coordinates distinguish the first line from the conjugate pair. The
conic allows a simultaneous scaling of all coordinates and a possible swap of
the conjugate pair. In particular one bit determines the projective action.
-/

namespace Paper60.Row30
open Matrix
set_option autoImplicit false

namespace Disc

private def quintic (x y z : ℂ) : ℂ := x * y * z * conic x y z

private theorem swap (x y z : ℂ) : quintic x z y = quintic x y z := by
  unfold quintic conic
  ring

/-- Recover the four coefficients needed below by evaluating away from the lines. -/
private theorem coefficients {A B C D E F : ℂ}
    (h : ∀ x y z : ℂ, x * y * z *
      (A * x ^ 2 + B * y ^ 2 + C * z ^ 2 + D * x * y + E * x * z + F * y * z) = 0) :
    A = 0 ∧ D = 0 ∧ E = 0 ∧ F = 0 := by
  have hp := h 1 1 1
  have hx := h (-1) 1 1
  have hy := h 1 (-1) 1
  have hz := h 1 1 (-1)
  refine ⟨?_, ?_, ?_, ?_⟩
  · linear_combination (h 2 1 1 - 3 * hp - hx) / 6
  · linear_combination (hp + hx + hy - hz) / 4
  · linear_combination (hp + hx - hy + hz) / 4
  · linear_combination (hp - hx + hy + hz) / 4

private theorem scalar {a b c k : ℂ} (ha : a ≠ 0) (hd : a * b * c ≠ 0)
    (h : ∀ x y z : ℂ, quintic (a*x) (b*y) (c*z) = k * quintic x y z) :
    b = a ∧ c = a := by
  let d := a * b * c
  obtain ⟨hxx, hxy, hxz, _⟩ := coefficients
    (A := 20 * (d * a ^ 2 - k)) (B := 8 * (d * b ^ 2 - k)) (C := 8 * (d * c ^ 2 - k))
    (D := -25 * (d * a * b - k)) (E := -25 * (d * a * c - k))
    (F := 14 * (d * b * c - k)) (by
      intro x y z
      have hh := h x y z
      unfold quintic conic at hh
      unfold d
      linear_combination hh)
  have hda : d * a ≠ 0 := mul_ne_zero hd ha
  constructor
  · apply mul_left_cancel₀ hda
    linear_combination -hxy / 25 - hxx / 20
  · apply mul_left_cancel₀ hda
    linear_combination -hxz / 25 - hxx / 20

/-- The first coordinate cannot be exchanged with the second. Comparing the
x² and xy coefficients gives 5a = 2b, incompatible with xz and yz. -/
private theorem moved {a b c k : ℂ} (hk : k ≠ 0)
    (h : ∀ x y z : ℂ, quintic (a*x) (b*y) (c*z) = k * quintic y x z) :
    False := by
  let d := a * b * c
  obtain ⟨hxx, hxy, hxz, hyz⟩ := coefficients
    (A := 20 * d * a ^ 2 - 8 * k) (B := 8 * d * b ^ 2 - 20 * k)
    (C := 8 * (d * c ^ 2 - k)) (D := -25 * (d * a * b - k))
    (E := -25 * d * a * c - 14 * k) (F := 14 * d * b * c + 25 * k) (by
      intro x y z
      have hh := h x y z
      unfold quintic conic at hh
      unfold d
      linear_combination hh)
  have hda : d * a ≠ 0 := by
    intro hz
    apply hk
    linear_combination hxy / 25 + b * hz
  have hab : 5 * a = 2 * b := by
    apply mul_left_cancel₀ hda
    linear_combination hxx / 4 + 2 * hxy / 25
  apply hk
  linear_combination (7 * hxz + 5 * hyz + 35 * d * c * hab) / 27

private theorem on_vectors {M : M3} {k : ℂ}
    (h : ∀ t : V3, form (M *ᵥ t) = k * form t) (x y z : ℂ) :
    quintic (M 0 0*x + M 0 1*y + M 0 2*z) (M 1 0*x + M 1 1*y + M 1 2*z)
      (M 2 0*x + M 2 1*y + M 2 2*z) = k * quintic x y z := by
  have hh := h ![x, y, z]
  simp only [form, Matrix.mulVec, Matrix.vec3_dotProduct] at hh
  exact hh

def exchange : M3 := !![1,0,0; 0,0,1; 0,1,0]

/-- Classification in line coordinates. -/
theorem classify {M : M3} {k : ℂ} (hM : M.det ≠ 0) (hk : k ≠ 0)
    (h : ∀ t : V3, form (M *ᵥ t) = k * form t) :
    ∃ a : ℂ, a ≠ 0 ∧ (M = a • (1 : M3) ∨ M = a • exchange) := by
  obtain ⟨a, b, c, hd, hm⟩ := monomial hM hk h
  have ha := left_ne_zero_of_mul (left_ne_zero_of_mul hd)
  have he := on_vectors h
  rcases hm with rfl | rfl | rfl | rfl | rfl | rfl
  all_goals simp at he
  · obtain ⟨hb, hc⟩ := scalar ha hd he
    refine ⟨a, ha, Or.inl ?_⟩
    rw [hb, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  · obtain ⟨hb, hc⟩ := scalar ha hd (k := k) (fun x y z => by
      simpa only [swap x y z] using he x z y)
    refine ⟨a, ha, Or.inr ?_⟩
    rw [hb, hc]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [exchange]
  · exact (moved (a := a) (b := b) (c := c) hk (fun x y z => he y x z)).elim
  · exfalso
    apply moved (a := a) (b := c) (c := b) hk
    intro x y z
    simpa only [swap (a*x) (c*y) (b*z)] using he y x z
  · exfalso
    apply moved (a := a) (b := b) (c := c) hk
    intro x y z
    simpa only [swap y x z] using he y z x
  · exfalso
    apply moved (a := a) (b := c) (c := b) hk
    intro x y z
    simpa only [swap (a*x) (c*y) (b*z), swap y x z] using he y z x

end Disc

/-- True when the induced action interchanges the conjugate lines. -/
noncomputable def discLabel (B : M3) : Bool := by
  classical
  exact decide (Disc.change B 1 1 = 0)

/-- Normal form of a discriminant stabilizer in the three line coordinates. -/
theorem disc_normal {B : M3} (hB : B.det ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det) :
    ∃ a : ℂ, a ≠ 0 ∧ Disc.change B = a • (if discLabel B then Disc.exchange else (1 : M3)) := by
  obtain ⟨k, hk, h⟩ := h
  obtain ⟨a, ha, hm⟩ := Disc.classify (by rwa [Disc.det_change]) hk (Disc.form_change h)
  refine ⟨a, ha, ?_⟩
  rcases hm with hm | hm <;> simp [discLabel, hm, ha, Disc.exchange]

/-- The projective action of a discriminant stabilizer is determined by one bit. -/
theorem discLabel_eq {B B' : M3} (hB : B.det ≠ 0) (hB' : B'.det ≠ 0)
    (h : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B *ᵥ t)).det = c * (net t).det)
    (h' : ∃ c : ℂ, c ≠ 0 ∧ ∀ t : V3, (net (B' *ᵥ t)).det = c * (net t).det)
    (he : discLabel B = discLabel B') :
    ∃ u : ℂ, u ≠ 0 ∧ B = u • B' := by
  obtain ⟨a, ha, hm⟩ := disc_normal hB h
  obtain ⟨b, hb, hm'⟩ := disc_normal hB' h'
  refine ⟨a / b, div_ne_zero ha hb, Disc.change_cancel ?_⟩
  rw [hm, hm', he, smul_smul, div_mul_cancel₀ _ hb]

end Paper60.Row30
