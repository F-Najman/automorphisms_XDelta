import Mathlib

/-! # Discriminants of binary cubics and Möbius covariance

For a bidegree-`(3, 3)` polynomial `F(T, W) = Σ φᵢⱼ Tⁱ Wʲ` let `D(T)` be the discriminant of
`F(T, ·)` as a cubic in `W`. If two Möbius maps `M` (on `T`) and `m` (on `W`) transform `F` into
a multiple of itself, then `M` maps the roots of `D` to roots of `D` (`root_of_transform`),
provided `D` has degree exactly twelve. The proof uses the covariance
`disc(e ∘ m) = det(m)⁶ · disc(e)` of binary cubics (`disc3_mob`). -/

namespace Paper60.OpusBases.Genus4

open Polynomial

/-- The discriminant of `a W³ + b W² + c W + d`. -/
def disc3 {R : Type*} [CommRing R] (a b c d : R) : R :=
  b ^ 2 * c ^ 2 - 4 * a * c ^ 3 - 4 * b ^ 3 * d - 27 * a ^ 2 * d ^ 2 + 18 * a * b * c * d

/-- The coefficients (of `W³, W², W, 1`) of `Σⱼ eⱼ (αW + β)ʲ (γW + δ)³⁻ʲ`, with `e = (e₃, e₂, e₁, e₀)`. -/
def mobC {R : Type*} [CommRing R] (e3 e2 e1 e0 α β γ δ : R) : R × R × R × R :=
  (e3 * α ^ 3 + e2 * α ^ 2 * γ + e1 * α * γ ^ 2 + e0 * γ ^ 3,
   3 * e3 * α ^ 2 * β + e2 * (α ^ 2 * δ + 2 * α * β * γ) + e1 * (2 * α * γ * δ + β * γ ^ 2) +
     3 * e0 * γ ^ 2 * δ,
   3 * e3 * α * β ^ 2 + e2 * (2 * α * β * δ + β ^ 2 * γ) + e1 * (α * δ ^ 2 + 2 * β * γ * δ) +
     3 * e0 * γ * δ ^ 2,
   e3 * β ^ 3 + e2 * β ^ 2 * δ + e1 * β * δ ^ 2 + e0 * δ ^ 3)

theorem mobC_eval {R : Type*} [CommRing R] (e3 e2 e1 e0 α β γ δ W : R) :
    (mobC e3 e2 e1 e0 α β γ δ).1 * W ^ 3 + (mobC e3 e2 e1 e0 α β γ δ).2.1 * W ^ 2 +
      (mobC e3 e2 e1 e0 α β γ δ).2.2.1 * W + (mobC e3 e2 e1 e0 α β γ δ).2.2.2 =
    e3 * (α * W + β) ^ 3 + e2 * (α * W + β) ^ 2 * (γ * W + δ) +
      e1 * (α * W + β) * (γ * W + δ) ^ 2 + e0 * (γ * W + δ) ^ 3 := by
  simp only [mobC]
  ring

/-- **Covariance of the discriminant.** -/
theorem disc3_mob {R : Type*} [CommRing R] (e3 e2 e1 e0 α β γ δ : R) :
    disc3 (mobC e3 e2 e1 e0 α β γ δ).1 (mobC e3 e2 e1 e0 α β γ δ).2.1
      (mobC e3 e2 e1 e0 α β γ δ).2.2.1 (mobC e3 e2 e1 e0 α β γ δ).2.2.2 =
    (α * δ - β * γ) ^ 6 * disc3 e3 e2 e1 e0 := by
  simp only [mobC, disc3]
  ring

theorem disc3_smul {R : Type*} [CommRing R] (k a b c d : R) :
    disc3 (k * a) (k * b) (k * c) (k * d) = k ^ 4 * disc3 a b c d := by
  simp only [disc3]
  ring

/-- `Fⱼ(T) = Σᵢ φᵢⱼ Tⁱ`. -/
def coeffW (φ : Fin 4 → Fin 4 → ℂ) (j : Fin 4) (T : ℂ) : ℂ :=
  φ 0 j + φ 1 j * T + φ 2 j * T ^ 2 + φ 3 j * T ^ 3

/-- The homogenized `Fⱼ` at `(u : v)`. -/
def coeffWh (φ : Fin 4 → Fin 4 → ℂ) (j : Fin 4) (u v : ℂ) : ℂ :=
  φ 0 j * v ^ 3 + φ 1 j * u * v ^ 2 + φ 2 j * u ^ 2 * v + φ 3 j * u ^ 3

/-- `D(T)`, the discriminant of `F(T, ·)`. -/
def discT (φ : Fin 4 → Fin 4 → ℂ) (T : ℂ) : ℂ :=
  disc3 (coeffW φ 3 T) (coeffW φ 2 T) (coeffW φ 1 T) (coeffW φ 0 T)

/-- `F(T, W)`. -/
def evalF (φ : Fin 4 → Fin 4 → ℂ) (T W : ℂ) : ℂ :=
  coeffW φ 3 T * W ^ 3 + coeffW φ 2 T * W ^ 2 + coeffW φ 1 T * W + coeffW φ 0 T

/-- `F` transformed by `T ↦ (a'T + b')/(c'T + d')`, `W ↦ (aW + b)/(cW + d)` and homogenized. -/
def transF (φ : Fin 4 → Fin 4 → ℂ) (a' b' c' d' a b c d T W : ℂ) : ℂ :=
  coeffWh φ 3 (a' * T + b') (c' * T + d') * (a * W + b) ^ 3 +
    coeffWh φ 2 (a' * T + b') (c' * T + d') * (a * W + b) ^ 2 * (c * W + d) +
    coeffWh φ 1 (a' * T + b') (c' * T + d') * (a * W + b) * (c * W + d) ^ 2 +
    coeffWh φ 0 (a' * T + b') (c' * T + d') * (c * W + d) ^ 3

/-- Two cubics in `W` that agree everywhere have equal coefficients. -/
theorem cubic_coeffs_eq {p3 p2 p1 p0 q3 q2 q1 q0 : ℂ}
    (h : ∀ W : ℂ, p3 * W ^ 3 + p2 * W ^ 2 + p1 * W + p0 = q3 * W ^ 3 + q2 * W ^ 2 + q1 * W + q0) :
    p3 = q3 ∧ p2 = q2 ∧ p1 = q1 ∧ p0 = q0 := by
  have hP : (C p3 * X ^ 3 + C p2 * X ^ 2 + C p1 * X + C p0 : ℂ[X]) =
      C q3 * X ^ 3 + C q2 * X ^ 2 + C q1 * X + C q0 := by
    apply Polynomial.funext
    intro W
    simpa using h W
  have c (n : ℕ) := congrArg (fun P : ℂ[X] ↦ P.coeff n) hP
  have c3 := c 3
  have c2 := c 2
  have c1 := c 1
  have c0 := c 0
  simp [coeff_X, coeff_X_pow, coeff_C] at c3 c2 c1 c0
  exact ⟨c3, c2, c1, c0⟩

/-- **A Möbius transformation of `F` permutes the roots of `D`.** -/
theorem root_of_transform (φ : Fin 4 → Fin 4 → ℂ) (a' b' c' d' a b c d lam : ℂ)
    (hdet' : a' * d' - b' * c' ≠ 0) (hdet : a * d - b * c ≠ 0)
    (hlead : disc3 (φ 3 3) (φ 3 2) (φ 3 1) (φ 3 0) ≠ 0)
    (htr : ∀ T W, transF φ a' b' c' d' a b c d T W = lam * evalF φ T W)
    (z : ℂ) (hz : discT φ z = 0) :
    c' * z + d' ≠ 0 ∧ discT φ ((a' * z + b') / (c' * z + d')) = 0 := by
  set e : Fin 4 → ℂ := fun j ↦ coeffWh φ j (a' * z + b') (c' * z + d') with he
  -- the transformed cubic in `W`
  have hW : ∀ W, (mobC (e 3) (e 2) (e 1) (e 0) a b c d).1 * W ^ 3 +
      (mobC (e 3) (e 2) (e 1) (e 0) a b c d).2.1 * W ^ 2 +
      (mobC (e 3) (e 2) (e 1) (e 0) a b c d).2.2.1 * W +
      (mobC (e 3) (e 2) (e 1) (e 0) a b c d).2.2.2 =
      (lam * coeffW φ 3 z) * W ^ 3 + (lam * coeffW φ 2 z) * W ^ 2 + (lam * coeffW φ 1 z) * W +
        lam * coeffW φ 0 z := by
    intro W
    rw [mobC_eval]
    have := htr z W
    simp only [transF, evalF] at this
    simp only [he]
    linear_combination this
  obtain ⟨k3, k2, k1, k0⟩ := cubic_coeffs_eq hW
  have hd : (a * d - b * c) ^ 6 * disc3 (e 3) (e 2) (e 1) (e 0) = 0 := by
    rw [← disc3_mob, k3, k2, k1, k0, disc3_smul]
    simp only [discT] at hz
    rw [hz, mul_zero]
  have he0 : disc3 (e 3) (e 2) (e 1) (e 0) = 0 :=
    (mul_eq_zero.mp hd).resolve_left (pow_ne_zero 6 hdet)
  have hcd : c' * z + d' ≠ 0 := by
    intro h0
    have hab : a' * z + b' ≠ 0 := by
      intro h1
      exact hdet' (by linear_combination a' * h0 - c' * h1)
    have : disc3 (e 3) (e 2) (e 1) (e 0) =
        (a' * z + b') ^ 12 * disc3 (φ 3 3) (φ 3 2) (φ 3 1) (φ 3 0) := by
      simp only [he, coeffWh, h0, disc3]
      ring
    rw [this] at he0
    exact (mul_ne_zero (pow_ne_zero 12 hab) hlead) he0
  refine ⟨hcd, ?_⟩
  have : disc3 (e 3) (e 2) (e 1) (e 0) =
      (c' * z + d') ^ 12 * discT φ ((a' * z + b') / (c' * z + d')) := by
    simp only [he, coeffWh, discT, coeffW, disc3]
    field_simp
  rw [this] at he0
  exact (mul_eq_zero.mp he0).resolve_left (pow_ne_zero 12 hcd)

end Paper60.OpusBases.Genus4

#print axioms Paper60.OpusBases.Genus4.disc3_mob
#print axioms Paper60.OpusBases.Genus4.root_of_transform
