import Mathlib

/-!
# The Möbius stabilizer of the roots of `w⁷ + 69 w⁴ + 1008 w`

Let `Fh X Z = X⁷ Z + 69 X⁴ Z⁴ + 1008 X Z⁷` be the binary octic of the model
`y² = x⁷ + 69 x⁴ + 1008 x` of `X_Δ(21)`.  If `Fh (a w + b) (c w + d) = λ (w⁷ + 69 w⁴ + 1008 w)`
for all `w` and `a d - b c ≠ 0`, then either `b = c = 0` and `a³ = d³`, or `a = d = 0` and
`b³ = 1008 c³`.

The image `(a : c)` of `∞` is a root `(P : Q)` of `Fh`, and the expansion of `Fh` along the line
through `(P : Q)` in the direction `(b : d)` has vanishing coefficients of `t²` and `t³` (those of
`Fh (1, t) = t + 69 t⁴ + 1008 t⁷`).  For a root `ρ ≠ 0` this forces
`7 f'(ρ) f'''(ρ)/6 = 3 (f''(ρ)/2)²`, i.e. `ρ · P(ρ³) = 0` with
`P(u) = 98u³ + 7245u² + 66501u + 486864`, while `ρ³ = u` is a root of `u² + 69 u + 1008`; but
`P(u) = (98 u + 483)(u² + 69 u + 1008) − 65610 u`.  Hence `ρ = 0` or the root is `∞`.
-/

namespace Paper60.L21

open Polynomial

/-- The binary octic. -/
def Fh (X Z : ℂ) : ℂ := X ^ 7 * Z + 69 * X ^ 4 * Z ^ 4 + 1008 * X * Z ^ 7

/-- The affine model polynomial `w⁷ + 69 w⁴ + 1008 w`. -/
def octic (w : ℂ) : ℂ := w ^ 7 + 69 * w ^ 4 + 1008 * w

/-- A polynomial function of degree at most eight vanishing off zero is zero. -/
theorem coeffs_zero_of_forall (D : Fin 9 → ℂ)
    (h : ∀ t : ℂ, t ≠ 0 → ∑ k : Fin 9, D k * t ^ (k : ℕ) = 0) (k : Fin 9) : D k = 0 := by
  set p : ℂ[X] := ∑ j : Fin 9, C (D j) * X ^ (j : ℕ) with hp
  have hev (t : ℂ) : p.eval t = ∑ j : Fin 9, D j * t ^ (j : ℕ) := by
    simp [hp, eval_finsetSum]
  have hp0 : p = 0 := by
    apply Polynomial.eq_zero_of_infinite_isRoot
    apply Set.Infinite.mono _ (Set.finite_singleton (0 : ℂ)).infinite_compl
    intro t ht
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff] at ht
    show p.IsRoot t
    rw [IsRoot, hev]
    exact h t ht
  have hc := congrArg (fun q : ℂ[X] => q.coeff k) hp0
  simp only [hp, finsetSum_coeff, coeff_C_mul_X_pow, coeff_zero] at hc
  rw [Finset.sum_eq_single k] at hc
  · simpa using hc
  · intro j _ hj
    rw [ite_eq_right_iff]
    intro hkj
    exact absurd (Fin.ext hkj.symm) hj
  · simp

/-- The coefficients of `t²` and `t³` in `Fh (P + V t) (Q + U t)`. -/
def C2 (P V Q U : ℂ) : ℂ :=
  7 * P ^ 6 * V * U + 21 * P ^ 5 * V ^ 2 * Q + 414 * P ^ 4 * Q ^ 2 * U ^ 2 +
    1104 * P ^ 3 * V * Q ^ 3 * U + 414 * P ^ 2 * V ^ 2 * Q ^ 4 + 21168 * P * Q ^ 5 * U ^ 2 +
    7056 * V * Q ^ 6 * U

def C3 (P V Q U : ℂ) : ℂ :=
  21 * P ^ 5 * V ^ 2 * U + 35 * P ^ 4 * V ^ 3 * Q + 276 * P ^ 4 * Q * U ^ 3 +
    1656 * P ^ 3 * V * Q ^ 2 * U ^ 2 + 1656 * P ^ 2 * V ^ 2 * Q ^ 3 * U +
    276 * P * V ^ 3 * Q ^ 4 + 35280 * P * Q ^ 4 * U ^ 3 + 21168 * V * Q ^ 5 * U ^ 2

theorem expand (P V Q U μ₁ μ₄ μ₇ t : ℂ) :
    Fh (P + V * t) (Q + U * t) - (μ₁ * t + μ₄ * t ^ 4 + μ₇ * t ^ 7) =
      ∑ k : Fin 9, (![Fh P Q,
        P ^ 7 * U + 7 * P ^ 6 * V * Q + 276 * P ^ 4 * Q ^ 3 * U + 276 * P ^ 3 * V * Q ^ 4 +
          7056 * P * Q ^ 6 * U + 1008 * V * Q ^ 7 - μ₁,
        C2 P V Q U, C3 P V Q U,
        35 * P ^ 4 * V ^ 3 * U + 35 * P ^ 3 * V ^ 4 * Q + 69 * P ^ 4 * U ^ 4 +
          1104 * P ^ 3 * V * Q * U ^ 3 + 2484 * P ^ 2 * V ^ 2 * Q ^ 2 * U ^ 2 +
          1104 * P * V ^ 3 * Q ^ 3 * U + 69 * V ^ 4 * Q ^ 4 + 35280 * P * Q ^ 3 * U ^ 4 +
          35280 * V * Q ^ 4 * U ^ 3 - μ₄,
        35 * P ^ 3 * V ^ 4 * U + 21 * P ^ 2 * V ^ 5 * Q + 276 * P ^ 3 * V * U ^ 4 +
          1656 * P ^ 2 * V ^ 2 * Q * U ^ 3 + 1656 * P * V ^ 3 * Q ^ 2 * U ^ 2 +
          276 * V ^ 4 * Q ^ 3 * U + 21168 * P * Q ^ 2 * U ^ 5 + 35280 * V * Q ^ 3 * U ^ 4,
        21 * P ^ 2 * V ^ 5 * U + 7 * P * V ^ 6 * Q + 414 * P ^ 2 * V ^ 2 * U ^ 4 +
          1104 * P * V ^ 3 * Q * U ^ 3 + 414 * V ^ 4 * Q ^ 2 * U ^ 2 + 7056 * P * Q * U ^ 6 +
          21168 * V * Q ^ 2 * U ^ 5,
        7 * P * V ^ 6 * U + V ^ 7 * Q + 276 * P * V ^ 3 * U ^ 4 + 276 * V ^ 4 * Q * U ^ 3 +
          1008 * P * U ^ 7 + 7056 * V * Q * U ^ 6 - μ₇,
        V ^ 7 * U + 69 * V ^ 4 * U ^ 4 + 1008 * V * U ^ 7] : Fin 9 → ℂ) k * t ^ (k : ℕ) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, Matrix.cons_val_zero, Matrix.cons_val_succ,
    Fin.val_zero, Fin.val_succ, Fh, C2, C3]
  norm_num
  ring

/-- **The local obstruction.**  If the expansion of `Fh` through the root `(P : Q)` in a
transverse direction has the shape `μ₁ t + μ₄ t⁴ + μ₇ t⁷`, then `P = 0` or `Q = 0`. -/
theorem root_zero_or_inf (P V Q U μ₁ μ₄ μ₇ : ℂ) (hdet : P * U - Q * V ≠ 0)
    (h : ∀ t : ℂ, t ≠ 0 → Fh (P + V * t) (Q + U * t) = μ₁ * t + μ₄ * t ^ 4 + μ₇ * t ^ 7) :
    P = 0 ∨ Q = 0 := by
  have hz := coeffs_zero_of_forall _ (fun t ht => by
    rw [← expand P V Q U μ₁ μ₄ μ₇ t, h t ht, sub_self])
  have h0 : Fh P Q = 0 := by simpa using hz 0
  have h2 : C2 P V Q U = 0 := by simpa using hz 2
  have h3 : C3 P V Q U = 0 := by simpa using hz 3
  by_contra hne
  push Not at hne
  obtain ⟨hP, hQ⟩ := hne
  -- normalize `Q = 1`
  set ρ := P / Q with hρ
  set β := V / Q with hβ
  set δ := U / Q with hδ
  have eP : P = ρ * Q := by rw [hρ]; field_simp
  have eV : V = β * Q := by rw [hβ]; field_simp
  have eU : U = δ * Q := by rw [hδ]; field_simp
  have hQ8 : Q ^ 8 ≠ 0 := pow_ne_zero _ hQ
  have g0 : ρ ^ 7 + 69 * ρ ^ 4 + 1008 * ρ = 0 := by
    have : Fh P Q = Q ^ 8 * (ρ ^ 7 + 69 * ρ ^ 4 + 1008 * ρ) := by rw [eP, Fh]; ring
    rw [this] at h0
    exact (mul_eq_zero.mp h0).resolve_left hQ8
  have g2 : C2 ρ β 1 δ = 0 := by
    have : C2 P V Q U = Q ^ 8 * C2 ρ β 1 δ := by rw [eP, eV, eU, C2, C2]; ring
    rw [this] at h2
    exact (mul_eq_zero.mp h2).resolve_left hQ8
  have g3 : C3 ρ β 1 δ = 0 := by
    have : C3 P V Q U = Q ^ 8 * C3 ρ β 1 δ := by rw [eP, eV, eU, C3, C3]; ring
    rw [this] at h3
    exact (mul_eq_zero.mp h3).resolve_left hQ8
  have hρ0 : ρ ≠ 0 := div_ne_zero hP hQ
  set k := β - ρ * δ with hk
  have hk0 : k ≠ 0 := by
    intro hk0
    apply hdet
    rw [eP, eV, eU]
    have : β = ρ * δ := by linear_combination hk0
    rw [this]; ring
  set A₁ := 7 * ρ ^ 6 + 276 * ρ ^ 3 + 1008
  set A₂ := 21 * ρ ^ 5 + 414 * ρ ^ 2
  set A₃ := 35 * ρ ^ 4 + 276 * ρ
  have key : (7 * A₁ * A₃ - 3 * A₂ ^ 2) * k ^ 3 =
      7 * A₁ * C3 ρ β 1 δ - C2 ρ β 1 δ * (21 * A₁ * δ + 3 * A₂ * k) -
        (ρ ^ 7 + 69 * ρ ^ 4 + 1008 * ρ) *
          (392 * A₁ * δ ^ 3 - 28 * δ ^ 2 * (21 * A₁ * δ + 3 * A₂ * k)) := by
    simp only [C2, C3, hk, A₁, A₂, A₃]; ring
  rw [g2, g3, g0] at key
  have hΨ : 7 * A₁ * A₃ - 3 * A₂ ^ 2 = 0 := by
    have : (7 * A₁ * A₃ - 3 * A₂ ^ 2) * k ^ 3 = 0 := by rw [key]; ring
    exact (mul_eq_zero.mp this).resolve_right (pow_ne_zero _ hk0)
  set u := ρ ^ 3 with hu
  have hg : u ^ 2 + 69 * u + 1008 = 0 := by
    have : ρ * (u ^ 2 + 69 * u + 1008) = 0 := by rw [hu]; linear_combination g0
    exact (mul_eq_zero.mp this).resolve_left hρ0
  have hP4 : ρ * (98 * u ^ 3 + 7245 * u ^ 2 + 66501 * u + 486864) = 0 := by
    have : 7 * A₁ * A₃ - 3 * A₂ ^ 2 =
        4 * (ρ * (98 * u ^ 3 + 7245 * u ^ 2 + 66501 * u + 486864)) := by
      simp only [A₁, A₂, A₃, hu]; ring
    rw [this] at hΨ
    linear_combination hΨ / 4
  have hPu := (mul_eq_zero.mp hP4).resolve_left hρ0
  have hu0 : u = 0 := by
    have : 65610 * u = 0 := by linear_combination (98 * u + 483) * hg - hPu
    simpa using this
  rw [hu0] at hg
  norm_num at hg

/-- Coefficient comparison for `α w⁷ + 69 β w⁴ + 1008 γ w = 0`. -/
theorem three_coeffs {α β γ : ℂ} (h : ∀ w : ℂ, α * w ^ 7 + 69 * β * w ^ 4 + 1008 * γ * w = 0) :
    α = 0 ∧ β = 0 ∧ γ = 0 := by
  have h1 := h 1
  have h2 := h (-1)
  have h3 := h 2
  norm_num at h1 h2 h3
  have hb : β = 0 := by linear_combination (h1 + h2) / 138
  have hg : γ = 0 := by linear_combination (-(128 : ℂ) * h1 + h3 + (-(1104 : ℂ) + 128 * 69) * hb) / (2016 - 129024)
  refine ⟨?_, hb, hg⟩
  linear_combination h1 - 69 * hb - 1008 * hg

/-- **The stabilizer.** -/
theorem stabilizer (a b c d lam : ℂ) (hdet : a * d - b * c ≠ 0)
    (hid : ∀ w, Fh (a * w + b) (c * w + d) = lam * octic w) :
    (b = 0 ∧ c = 0 ∧ a ^ 3 = d ^ 3) ∨ (a = 0 ∧ d = 0 ∧ b ^ 3 = 1008 * c ^ 3) := by
  -- the image of `∞`
  have hinf : a = 0 ∨ c = 0 := by
    refine root_zero_or_inf a b c d lam (69 * lam) (1008 * lam)
      (by rwa [mul_comm c b]) fun t ht => ?_
    have := hid t⁻¹
    have e1 : Fh (a + b * t) (c + d * t) = t ^ 8 * Fh (a * t⁻¹ + b) (c * t⁻¹ + d) := by
      simp only [Fh]; field_simp
    rw [e1, this, octic]
    field_simp
  -- the image of `0`
  have hzero : b = 0 ∨ d = 0 := by
    refine root_zero_or_inf b a d c (1008 * lam) (69 * lam) lam
      (by intro h; apply hdet; linear_combination -h) fun t _ => ?_
    have := hid t
    rw [show b + a * t = a * t + b by ring, show d + c * t = c * t + d by ring, this, octic]
    ring
  rcases hinf with ha | hc
  · rcases hzero with hb | hd
    · exact absurd (by rw [ha, hb]; ring) hdet
    · right
      refine ⟨ha, hd, ?_⟩
      have hb0 : b ≠ 0 := by intro hb; apply hdet; rw [ha, hb]; ring
      have hc0 : c ≠ 0 := by intro hc; apply hdet; rw [ha, hc]; ring
      obtain ⟨h1, h2, -⟩ := three_coeffs (α := 1008 * b * c ^ 7 - lam)
        (β := b ^ 4 * c ^ 4 - lam) (γ := b ^ 7 * c / 1008 - lam) fun w => by
          have := hid w
          rw [ha, hd, Fh, octic] at this
          linear_combination this
      have : (b * c ^ 4) * (b ^ 3 - 1008 * c ^ 3) = 0 := by linear_combination h2 - h1
      have hbc : b * c ^ 4 ≠ 0 := mul_ne_zero hb0 (pow_ne_zero _ hc0)
      linear_combination (mul_eq_zero.mp this).resolve_left hbc
  · rcases hzero with hb | hd
    · left
      refine ⟨hb, hc, ?_⟩
      have ha0 : a ≠ 0 := by intro ha; apply hdet; rw [ha, hb]; ring
      have hd0 : d ≠ 0 := by intro hd; apply hdet; rw [hd, hb]; ring
      obtain ⟨h1, h2, -⟩ := three_coeffs (α := a ^ 7 * d - lam)
        (β := a ^ 4 * d ^ 4 - lam) (γ := a * d ^ 7 - lam) fun w => by
          have := hid w
          rw [hb, hc, Fh, octic] at this
          linear_combination this
      have : (a ^ 4 * d) * (a ^ 3 - d ^ 3) = 0 := by linear_combination h1 - h2
      have had : a ^ 4 * d ≠ 0 := mul_ne_zero (pow_ne_zero _ ha0) hd0
      linear_combination (mul_eq_zero.mp this).resolve_left had
    · exact absurd (by rw [hc, hd]; ring) hdet

#print axioms stabilizer

end Paper60.L21
