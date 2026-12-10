import Mathlib

/-! # The six roots of `-w⁶ - 9w⁴ - 11w² + 37` and the pair determinants

The roots are `±x, ±y, ±z`, where `x², y², z²` are the roots of `U³ + 9U² + 11U - 37`.
A partition of the roots into three pairs `{pᵢ, qᵢ}` is the set of orbits of a Möbius involution
only if the vectors `(pᵢ qᵢ, pᵢ + qᵢ, 1)` are linearly dependent.  We prove that this determinant
is nonzero for every partition other than `{±x}, {±y}, {±z}` (up to relabelling there are two
shapes, `typeA` and `typeB`). -/

namespace Paper60.Base37.Stab

/-- The relations satisfied by the square roots of the roots of `U³ + 9U² + 11U - 37`. -/
structure Roots (x y z : ℂ) : Prop where
  e1 : x ^ 2 + y ^ 2 + z ^ 2 = -9
  e2 : x ^ 2 * y ^ 2 + x ^ 2 * z ^ 2 + y ^ 2 * z ^ 2 = 11
  e3 : x ^ 2 * y ^ 2 * z ^ 2 = 37

/-- The sextic. -/
def sextic (w : ℂ) : ℂ := -w ^ 6 - 9 * w ^ 4 - 11 * w ^ 2 + 37

/-- Membership in the set of six roots. -/
def InR (x y z p : ℂ) : Prop := p = x ∨ p = -x ∨ p = y ∨ p = -y ∨ p = z ∨ p = -z

/-- The determinant of the rows `(pᵢ qᵢ, pᵢ + qᵢ, 1)`. -/
def det3 (p1 q1 p2 q2 p3 q3 : ℂ) : ℂ :=
  p1 * q1 * ((p2 + q2) - (p3 + q3)) - (p1 + q1) * (p2 * q2 - p3 * q3) +
    (p2 * q2 * (p3 + q3) - p3 * q3 * (p2 + q2))

namespace Roots

variable {x y z : ℂ}

theorem swap12 (h : Roots x y z) : Roots y x z :=
  ⟨by linear_combination h.e1, by linear_combination h.e2, by linear_combination h.e3⟩

theorem swap23 (h : Roots x y z) : Roots x z y :=
  ⟨by linear_combination h.e1, by linear_combination h.e2, by linear_combination h.e3⟩

theorem neg1 (h : Roots x y z) : Roots (-x) y z :=
  ⟨by linear_combination h.e1, by linear_combination h.e2, by linear_combination h.e3⟩

theorem neg2 (h : Roots x y z) : Roots x (-y) z :=
  ⟨by linear_combination h.e1, by linear_combination h.e2, by linear_combination h.e3⟩

theorem neg3 (h : Roots x y z) : Roots x y (-z) :=
  ⟨by linear_combination h.e1, by linear_combination h.e2, by linear_combination h.e3⟩

theorem cubic (h : Roots x y z) : (x ^ 2) ^ 3 + 9 * (x ^ 2) ^ 2 + 11 * x ^ 2 - 37 = 0 := by
  linear_combination (x ^ 2) ^ 2 * h.e1 - x ^ 2 * h.e2 + h.e3

theorem ne_zero (h : Roots x y z) : x ≠ 0 := by
  rintro rfl
  have := h.e3
  norm_num at this

theorem sq_ne (h : Roots x y z) : x ^ 2 ≠ y ^ 2 := by
  intro hxy
  have hW : z ^ 2 = -9 - 2 * x ^ 2 := by linear_combination h.e1 + hxy
  have h1 : 3 * (x ^ 2) ^ 2 + 18 * x ^ 2 + 11 = 0 := by
    linear_combination -h.e2 - (x ^ 2 + z ^ 2) * hxy + 2 * x ^ 2 * hW
  have h2 : 2 * (x ^ 2) ^ 3 + 9 * (x ^ 2) ^ 2 + 37 = 0 := by
    linear_combination -h.e3 + (x ^ 2) ^ 2 * hW - x ^ 2 * z ^ 2 * hxy
  have hV : x ^ 2 = -9 / 2 := by
    linear_combination (3 / 32) * h2 - (3 / 32) * (2 * x ^ 2 / 3 - 1) * h1
  rw [hV] at h1
  norm_num at h1

theorem sextic_eq (h : Roots x y z) (w : ℂ) :
    sextic w = -((w ^ 2 - x ^ 2) * (w ^ 2 - y ^ 2) * (w ^ 2 - z ^ 2)) := by
  unfold sextic
  linear_combination (-w ^ 4) * h.e1 + w ^ 2 * h.e2 - h.e3

theorem sextic_eq_zero_iff (h : Roots x y z) (w : ℂ) : sextic w = 0 ↔ InR x y z w := by
  rw [h.sextic_eq, neg_eq_zero, mul_eq_zero, mul_eq_zero, sub_eq_zero, sub_eq_zero, sub_eq_zero,
    sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg, sq_eq_sq_iff_eq_or_eq_neg]
  unfold InR
  tauto

theorem ne_neg (h : Roots x y z) : x ≠ -x := by
  intro hx
  exact h.ne_zero (by linear_combination hx / 2)

theorem ne_of_sq (h : Roots x y z) : x ≠ y := fun hxy => h.sq_ne (by rw [hxy])

theorem ne_neg_of_sq (h : Roots x y z) : x ≠ -y := fun hxy => h.sq_ne (by rw [hxy]; ring)

/-- **Partitions of shape A**: `{x, -x}, {y, z}, {-y, -z}`. -/
theorem typeA (h : Roots x y z) : det3 x (-x) y z (-y) (-z) ≠ 0 := by
  have e : det3 x (-x) y z (-y) (-z) = -2 * (y + z) * (x ^ 2 + y * z) := by unfold det3; ring
  rw [e]
  have hyz : y + z ≠ 0 := by
    intro h0
    exact h.swap12.swap23.sq_ne (by rw [show z = -y by linear_combination h0]; ring)
  have hx : x ^ 2 + y * z ≠ 0 := by
    intro h0
    have hc := h.cubic
    have h37 : (x ^ 2) ^ 3 = 37 := by
      linear_combination h.e3 + (x ^ 2 - y * z) * x ^ 2 * h0
    have h9 : x ^ 2 * (9 * x ^ 2 + 11) = 0 := by linear_combination hc - h37
    rcases mul_eq_zero.mp h9 with h0' | h0'
    · rw [h0'] at h37; norm_num at h37
    · rw [show x ^ 2 = -11 / 9 by linear_combination h0' / 9] at h37; norm_num at h37
  exact mul_ne_zero (mul_ne_zero (by norm_num) hyz) hx

/-- **Partitions of shape B**: `{x, y}, {-y, z}, {-z, -x}`. -/
theorem typeB (h : Roots x y z) : det3 x y (-y) z (-z) (-x) ≠ 0 := by
  intro hD
  unfold det3 at hD
  have hK : x * (9 + x ^ 2 + 6 * y * z) - ((9 + y ^ 2) * y + (9 + z ^ 2) * z) = 0 := by
    linear_combination hD - (-x + y + z) * h.e1
  obtain ⟨A, hA⟩ : ∃ A : ℂ, A = x ^ 2 * (9 + x ^ 2) ^ 2 + 36 * x ^ 2 * y ^ 2 * z ^ 2 -
      (9 + y ^ 2) ^ 2 * y ^ 2 - (9 + z ^ 2) ^ 2 * z ^ 2 := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : ℂ, B = 12 * x ^ 2 * (9 + x ^ 2) - 2 * (9 + y ^ 2) * (9 + z ^ 2) :=
    ⟨_, rfl⟩
  have h1 : A + B * (y * z) = 0 := by
    rw [hA, hB]
    linear_combination (x * (9 + x ^ 2 + 6 * y * z) + ((9 + y ^ 2) * y + (9 + z ^ 2) * z)) * hK
  have h2 : A ^ 2 - B ^ 2 * (y ^ 2 * z ^ 2) = 0 := by linear_combination (A - B * (y * z)) * h1
  have hs : y ^ 2 + z ^ 2 = -9 - x ^ 2 := by linear_combination h.e1
  have hq : x ^ 2 * (y ^ 2 * z ^ 2) = 37 := by linear_combination h.e3
  have h3 : x ^ 2 * (x ^ 2 * A) ^ 2 - 37 * (x ^ 2 * B) ^ 2 = 0 := by
    linear_combination (x ^ 2) ^ 3 * h2 + (x ^ 2 * B) ^ 2 * hq
  have hA2 : x ^ 2 * A = x ^ 2 * x ^ 2 * (9 + x ^ 2) ^ 2 + 36 * x ^ 2 * (x ^ 2 * (y ^ 2 * z ^ 2)) -
      (81 * x ^ 2 * (y ^ 2 + z ^ 2) + 18 * x ^ 2 * (y ^ 2 + z ^ 2) ^ 2 -
        36 * (x ^ 2 * (y ^ 2 * z ^ 2)) + x ^ 2 * (y ^ 2 + z ^ 2) ^ 3 -
          3 * (x ^ 2 * (y ^ 2 * z ^ 2)) * (y ^ 2 + z ^ 2)) := by
    rw [hA]; ring
  have hB2 : x ^ 2 * B = 12 * x ^ 2 * x ^ 2 * (9 + x ^ 2) -
      2 * (81 * x ^ 2 + 9 * (x ^ 2 * (y ^ 2 + z ^ 2)) + x ^ 2 * (y ^ 2 * z ^ 2)) := by
    rw [hB]; ring
  rw [hs, hq] at hA2 hB2
  rw [hA2, hB2] at h3
  have hc := h.cubic
  have h6 : -202612 + 110889 * x ^ 2 + 1503162 * (x ^ 2) ^ 2 + 1610499 * (x ^ 2) ^ 3 -
      371628 * (x ^ 2) ^ 4 - 38061 * (x ^ 2) ^ 5 + 3930 * (x ^ 2) ^ 6 + 1053 * (x ^ 2) ^ 7 +
      108 * (x ^ 2) ^ 8 + 4 * (x ^ 2) ^ 9 = 0 := by
    linear_combination h3
  have hfin : (8433184741632 : ℂ) = 0 := by
    linear_combination (-232371004392 - 68642287002 * x ^ 2 - 43047892017 * (x ^ 2) ^ 2 +
      14468799717 * (x ^ 2) ^ 3 + 1153328787 * (x ^ 2) ^ 4 - 191212083 * (x ^ 2) ^ 5 -
      42727014 * (x ^ 2) ^ 6 - 4103460 * (x ^ 2) ^ 7 - 147096 * (x ^ 2) ^ 8) * hc +
      (812106 + 363933 * x ^ 2 + 36774 * (x ^ 2) ^ 2) * h6
  norm_num at hfin

end Roots

/-- **Cramer's rule** for the involution equations `γ p q - α (p + q) - β = 0`. -/
theorem cramer {α β γ p1 q1 p2 q2 p3 q3 : ℂ}
    (h1 : γ * p1 * q1 - α * (p1 + q1) - β = 0) (h2 : γ * p2 * q2 - α * (p2 + q2) - β = 0)
    (h3 : γ * p3 * q3 - α * (p3 + q3) - β = 0) (hd : det3 p1 q1 p2 q2 p3 q3 ≠ 0) :
    γ = 0 ∧ β = 0 := by
  have hg : γ * det3 p1 q1 p2 q2 p3 q3 = 0 := by
    unfold det3
    linear_combination ((p2 + q2) - (p3 + q3)) * h1 + ((p3 + q3) - (p1 + q1)) * h2 +
      ((p1 + q1) - (p2 + q2)) * h3
  have hb : β * det3 p1 q1 p2 q2 p3 q3 = 0 := by
    unfold det3
    linear_combination -((p2 * q2 * (p3 + q3) - p3 * q3 * (p2 + q2)) * h1 +
      (p3 * q3 * (p1 + q1) - p1 * q1 * (p3 + q3)) * h2 +
      (p1 * q1 * (p2 + q2) - p2 * q2 * (p1 + q1)) * h3)
  exact ⟨(mul_eq_zero.mp hg).resolve_right hd, (mul_eq_zero.mp hb).resolve_right hd⟩

/-- Existence of the roots. -/
theorem exists_roots : ∃ x y z : ℂ, Roots x y z := by
  have hdeg : (Polynomial.X ^ 3 + Polynomial.C (9 : ℂ) * Polynomial.X ^ 2 +
      Polynomial.C 11 * Polynomial.X - Polynomial.C 37).degree = 3 := by compute_degree!
  obtain ⟨U, hU⟩ := Complex.exists_root (f := Polynomial.X ^ 3 + Polynomial.C 9 * Polynomial.X ^ 2 +
    Polynomial.C 11 * Polynomial.X - Polynomial.C 37) (by rw [hdeg]; norm_num)
  simp only [Polynomial.IsRoot, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X] at hU
  obtain ⟨δ, hδ⟩ := IsAlgClosed.isSquare ((9 + U) ^ 2 - 4 * (U ^ 2 + 9 * U + 11))
  set V := (-(9 + U) + δ) / 2 with hV
  set W := -(9 + U) - V with hW
  obtain ⟨x, hx⟩ := IsAlgClosed.isSquare U
  obtain ⟨y, hy⟩ := IsAlgClosed.isSquare V
  obtain ⟨z, hz⟩ := IsAlgClosed.isSquare W
  have hVW : V * W = U ^ 2 + 9 * U + 11 := by
    rw [hW, hV]; linear_combination (1 / 4) * hδ
  have hsum : V + W = -(9 + U) := by rw [hW]; ring
  refine ⟨x, y, z, ?_, ?_, ?_⟩
  · rw [sq, sq, sq, ← hx, ← hy, ← hz]; linear_combination hsum
  · rw [sq, sq, sq, ← hx, ← hy, ← hz]
    linear_combination hVW + U * hsum
  · rw [sq, sq, sq, ← hx, ← hy, ← hz]
    linear_combination U * hVW + hU

end Paper60.Base37.Stab
