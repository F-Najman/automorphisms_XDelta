import Paper60.IndependentWork.X13BranchStabilizer.Result

/-! # Stage `X16Hyperelliptic` (parent P12)

Published model of `X₁(16)`: `y² = f₁₆(x) = x (x² + 1)(x² + 2x - 1) = x⁵ + 2x⁴ + 2x² - x`.
Its six branch points in `ℙ¹` are `∞, 0, ±i, -1 ± √2`.

`result`: over every algebraically closed field `K` of characteristic zero, the Möbius
transformations of `ℙ¹(K)` that preserve these six branch points form a set of exactly 4 maps
(a Klein four-group).

Method. With `t² = -1` (`t = i`) and `ζ² = t` (so `ζ⁴ = -1`), the coordinate
`x = t (w + 1)/(1 - w)` (matrix `P = (t t; -1 1)`) turns the homogenised sextic into
`-8 t (1 + t) · u v (u² - v²)(u² - t v²)` (`F16_W`), so the branch set becomes
`{∞, 0, ±1, ±ζ}` (`P_mem_iff`). If `g = (a b; c d)` preserves this set, the `u⁴v²` coefficient
`G₂` of `FW(au + bv, cu + dv)` vanishes (`even_part`, which uses only the images of
`∞, 0, ±1, ±ζ`). Writing `a = pc`, `b = qd`, `G₂ = c⁴ d² Φ(p, q)`, and `Φ(p,q) ≠ 0` for distinct
finite nonzero branch points (`Phi_ne`); the cases with a coordinate `0`/`∞` are handled
directly (`classify`). So `g` is diagonal or antidiagonal, and then `g ∈ {w, -w, ζ/w, -ζ/w}`
(`w_cover`). Conjugating back gives the four maps (`projStab_eq`). They are distinct
(`mob_injective`). `model_lift` lifts each of them to `y² = F₁₆(x, z)`.

This is a statement about the published model only. The model is **not** compared with the
modular curve `Analytic.Curve (Gamma1 16)` here.
-/

namespace Paper60.IndependentWork.X16Hyperelliptic

open OnePoint
open scoped Pointwise
open Paper60.IndependentWork.X13BranchStabilizer (mk2 mk2_00 mk2_01 mk2_10 mk2_11 det_ne_zero'
  smul_eq_of_mem_iff mk2_eq act_diag act_anti)

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-! ## Part 1. Pure algebra -/

section Algebra

variable {K : Type*} [Field K]

/-- The published model of `X₁(16)`: `y² = f₁₆(x)`. -/
def f16 (x : K) : K := x * (x ^ 2 + 1) * (x ^ 2 + 2 * x - 1)

theorem f16_eq_poly (x : K) : f16 x = x ^ 5 + 2 * x ^ 4 + 2 * x ^ 2 - x := by
  unfold f16; ring

/-- Homogenised sextic `F₁₆(x, z) = z⁶ f₁₆(x/z)` (degree 6, so `∞` is a branch point). -/
def F16 (x z : K) : K := z * x * (x ^ 2 + z ^ 2) * (x ^ 2 + 2 * x * z - z ^ 2)

theorem F16_div (x z : K) (hz : z ≠ 0) : F16 x z = z ^ 6 * f16 (x / z) := by
  unfold F16 f16; field_simp

/-- The sextic in the coordinate `w`: `u v (u² - v²)(u² - t v²)`. -/
def FW (t u v : K) : K := u * v * (u ^ 2 - v ^ 2) * (u ^ 2 - t * v ^ 2)

/-- Its dehomogenisation `w (w² - 1)(w² - t)`. -/
def fw (t w : K) : K := w * (w ^ 2 - 1) * (w ^ 2 - t)

theorem FW_zero_right (t u : K) : FW t u 0 = 0 := by unfold FW; ring

theorem FW_div (t x z : K) (hz : z ≠ 0) : FW t x z = z ^ 6 * fw t (x / z) := by
  unfold FW fw; field_simp

/-- **Coordinate change.** If `t² = -1`, then `F₁₆(t(u+v), v-u) = -8t(1+t) · FW(u,v)`. -/
theorem F16_W {t : K} (ht : t ^ 2 = -1) (u v : K) :
    F16 (t * u + t * v) (-u + v) = -8 * t * (1 + t) * FW t u v := by
  unfold F16 FW
  linear_combination (t * (v ^ 2 - u ^ 2) * ((t ^ 2 + 1) * (u + v) ^ 4 +
      (u + v) ^ 2 * (-2 * (u ^ 2 + v ^ 2) + 2 * t * (v ^ 2 - u ^ 2) - 4 * u * v)) -
      8 * u * v * (v ^ 2 - u ^ 2) ^ 2 -
      8 * u * v * (v ^ 2 - u ^ 2) * (u ^ 2 - (1 + t) * v ^ 2)) * ht

/-- Coefficients `G₀,…,G₆` of `FW(a w + b, c w + d) = ∑ Gₖ w^{6-k}`. -/
def Gc (t a b c d : K) : Fin 7 → K
  | 0 => a ^ 5 * c - (1 + t) * (a ^ 3 * c ^ 3) + t * (a * c ^ 5)
  | 1 => (5 * a ^ 4 * b * c + a ^ 5 * d) - (1 + t) * (3 * a ^ 2 * b * c ^ 3 + 3 * a ^ 3 * c ^ 2 * d) +
      t * (5 * a * c ^ 4 * d + b * c ^ 5)
  | 2 => (10 * a ^ 3 * b ^ 2 * c + 5 * a ^ 4 * b * d) -
      (1 + t) * (3 * a * b ^ 2 * c ^ 3 + 9 * a ^ 2 * b * c ^ 2 * d + 3 * a ^ 3 * c * d ^ 2) +
      t * (10 * a * c ^ 3 * d ^ 2 + 5 * b * c ^ 4 * d)
  | 3 => (10 * a ^ 2 * b ^ 3 * c + 10 * a ^ 3 * b ^ 2 * d) -
      (1 + t) * (b ^ 3 * c ^ 3 + 9 * a * b ^ 2 * c ^ 2 * d + 9 * a ^ 2 * b * c * d ^ 2 + a ^ 3 * d ^ 3) +
      t * (10 * a * c ^ 2 * d ^ 3 + 10 * b * c ^ 3 * d ^ 2)
  | 4 => (5 * a * b ^ 4 * c + 10 * a ^ 2 * b ^ 3 * d) -
      (1 + t) * (3 * b ^ 3 * c ^ 2 * d + 9 * a * b ^ 2 * c * d ^ 2 + 3 * a ^ 2 * b * d ^ 3) +
      t * (5 * a * c * d ^ 4 + 10 * b * c ^ 2 * d ^ 3)
  | 5 => (b ^ 5 * c + 5 * a * b ^ 4 * d) - (1 + t) * (3 * b ^ 3 * c * d ^ 2 + 3 * a * b ^ 2 * d ^ 3) +
      t * (a * d ^ 5 + 5 * b * c * d ^ 4)
  | 6 => b ^ 5 * d - (1 + t) * (b ^ 3 * d ^ 3) + t * (b * d ^ 5)

theorem FW_subst (t a b c d w : K) :
    FW t (a * w + b) (c * w + d) =
      Gc t a b c d 0 * w ^ 6 + Gc t a b c d 1 * w ^ 5 + Gc t a b c d 2 * w ^ 4 +
      Gc t a b c d 3 * w ^ 3 + Gc t a b c d 4 * w ^ 2 + Gc t a b c d 5 * w + Gc t a b c d 6 := by
  simp only [FW, Gc]; ring

/-- **Even part.** If a sextic `∑ gₖ w^{6-k}` vanishes at `∞` (`g₀ = 0`), `0`, `±1`, `±ζ`
with `ζ² = t`, `t² = -1`, then `(1 + t) g₂ = 0`. -/
theorem even_part [CharZero K] {g0 g1 g2 g3 g4 g5 g6 ζ t : K} (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1)
    (ei : g0 = 0) (e0 : g6 = 0) (e1 : g0 + g1 + g2 + g3 + g4 + g5 + g6 = 0)
    (em1 : g0 - g1 + g2 - g3 + g4 - g5 + g6 = 0)
    (ez : g0 * ζ ^ 6 + g1 * ζ ^ 5 + g2 * ζ ^ 4 + g3 * ζ ^ 3 + g4 * ζ ^ 2 + g5 * ζ + g6 = 0)
    (emz : g0 * ζ ^ 6 - g1 * ζ ^ 5 + g2 * ζ ^ 4 - g3 * ζ ^ 3 + g4 * ζ ^ 2 - g5 * ζ + g6 = 0) :
    (1 + t) * g2 = 0 := by
  linear_combination (t / 2) * (e1 + em1) - (1 / 2) * (ez + emz) - (t - 1) * e0 - 2 * t * ei +
    (g0 * (ζ ^ 4 + ζ ^ 2 * t + t ^ 2) + g2 * (ζ ^ 2 + t) + g4) * hζ + (g0 * t + g2) * ht

section CharZero

variable [CharZero K] {t : K}

theorem t_ne_zero (ht : t ^ 2 = -1) : t ≠ 0 := by
  rintro rfl; norm_num at ht

theorem one_add_t_ne (ht : t ^ 2 = -1) : 1 + t ≠ 0 := by
  intro h
  have : t = -1 := by linear_combination h
  rw [this] at ht; norm_num at ht

/-- `t` is not a number `r` with `r² + 1 ≠ 0`. -/
theorem t_ne_of (ht : t ^ 2 = -1) {r : K} (hr : r ^ 2 + 1 ≠ 0) : t ≠ r := by
  rintro rfl; exact hr (by rw [ht]; ring)

/-- The polar `Φ(p, q)`: `G₂(pc, qd, c, d) = c⁴ d² Φ(p, q)` (`Gc_two_scaled`). -/
def Phi (t p q : K) : K :=
  p * (10 * p ^ 2 * q ^ 2 - 3 * (1 + t) * (p ^ 2 + q ^ 2) + 10 * t) +
    q * (5 * p ^ 4 - 9 * (1 + t) * p ^ 2 + 5 * t)

theorem Gc_two_scaled (p q c d : K) :
    Gc t (p * c) (q * d) c d 2 = c ^ 4 * d ^ 2 * Phi t p q := by
  simp only [Gc, Phi]; ring

/-- **Distinct finite nonzero branch points are not polar-conjugate.** -/
theorem Phi_ne (ht : t ^ 2 = -1) {p q : K} (hp : p ^ 2 = 1 ∨ p ^ 2 = t)
    (hq : q ^ 2 = 1 ∨ q ^ 2 = t) (hpq : p ≠ q) : Phi t p q ≠ 0 := by
  have h1t := one_add_t_ne ht
  have ht0 := t_ne_zero ht
  have hpq' : p - q ≠ 0 := sub_ne_zero.mpr hpq
  rcases hp with hp | hp <;> rcases hq with hq | hq
  · have hp4 : p ^ 4 = 1 := by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp]; norm_num
    have e : Phi t p q = 4 * (1 + t) * (p - q) := by unfold Phi; rw [hp4, hp, hq]; ring
    rw [e]; exact mul_ne_zero (mul_ne_zero (by norm_num) h1t) hpq'
  · have hp4 : p ^ 4 = 1 := by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp]; norm_num
    have e : Phi t p q = p * (20 * t - 3 * (1 + t) ^ 2) - 4 * (1 + t) * q := by
      unfold Phi; rw [hp4, hp, hq]; ring
    intro h
    rw [e] at h
    have h2 : p * (14 * t) = 4 * (1 + t) * q := by linear_combination h + 3 * p * ht
    have h3 : (164 : K) = 0 := by
      linear_combination -(p * 14 * t + 4 * (1 + t) * q) * h2 + 196 * t ^ 2 * hp -
        16 * (1 + t) ^ 2 * hq + (164 - 16 * t) * ht
    norm_num at h3
  · have hp4 : p ^ 4 = t ^ 2 := by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp]
    have e : Phi t p q = p * (20 * t - 3 * (1 + t) ^ 2) + q * (-4 * t ^ 2 - 4 * t) := by
      unfold Phi; rw [hp4, hp, hq]; ring
    intro h
    rw [e] at h
    have h2 : p * (14 * t) = (4 * t - 4) * q := by linear_combination h + (3 * p + 4 * q) * ht
    have h3 : (164 : K) * t = 0 := by
      linear_combination -(p * 14 * t + (4 * t - 4) * q) * h2 + 196 * t ^ 2 * hp -
        16 * (t - 1) ^ 2 * hq + (196 * t - 16) * ht
    rcases mul_eq_zero.mp h3 with h | h
    · norm_num at h
    · exact ht0 h
  · have hp4 : p ^ 4 = t ^ 2 := by rw [show p ^ 4 = (p ^ 2) ^ 2 by ring, hp]
    have e : Phi t p q = 4 * t * (1 + t) * (p - q) := by unfold Phi; rw [hp4, hp, hq]; ring
    rw [e]; exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ht0) h1t) hpq'

/-- A finite nonzero zero of `FW` has slope `p` with `p² ∈ {1, t}`. -/
theorem slope_of_FW {a c : K} (ha : a ≠ 0) (hc : c ≠ 0) (h : FW t a c = 0) :
    ∃ p, a = p * c ∧ p ≠ 0 ∧ (p ^ 2 = 1 ∨ p ^ 2 = t) := by
  refine ⟨a / c, by field_simp, div_ne_zero ha hc, ?_⟩
  have e : FW t a c = c ^ 6 * (a / c) * ((a / c) ^ 2 - 1) * ((a / c) ^ 2 - t) := by
    unfold FW; field_simp
  rw [e] at h
  have hc6 : c ^ 6 ≠ 0 := pow_ne_zero _ hc
  have had : a / c ≠ 0 := div_ne_zero ha hc
  rcases mul_eq_zero.mp h with h | h
  · rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · exact absurd h hc6
      · exact absurd h had
    · left; linear_combination h
  · right; linear_combination h

/-- **Classification.** If `g = (a b; c d)` is invertible, `g(∞), g(0)` are branch points and
`G₂ = 0`, then `g` is diagonal or antidiagonal. -/
theorem classify (ht : t ^ 2 = -1) {a b c d : K} (hdet : a * d - b * c ≠ 0)
    (hac : FW t a c = 0) (hbd : FW t b d = 0) (hG : Gc t a b c d 2 = 0) :
    (b = 0 ∧ c = 0) ∨ (a = 0 ∧ d = 0) := by
  have ht0 := t_ne_zero ht
  by_cases ha : a = 0
  · subst ha
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have hc : c ≠ 0 := by rintro rfl; simp at hdet
    have e : Gc t 0 b c d 2 = 5 * t * b * c ^ 4 * d := by simp only [Gc]; ring
    rw [e] at hG
    right; refine ⟨rfl, ?_⟩
    simpa [ht0, hb, hc] using hG
  by_cases hc : c = 0
  · subst hc
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    have e : Gc t a b 0 d 2 = 5 * a ^ 4 * b * d := by simp only [Gc]; ring
    rw [e] at hG
    left; refine ⟨?_, rfl⟩
    simpa [ha, hd] using hG
  exfalso
  obtain ⟨p, rfl, hp0, hp⟩ := slope_of_FW ha hc hac
  by_cases hb : b = 0
  · subst hb
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    have e : Gc t (p * c) 0 c d 2 = p * c ^ 4 * d ^ 2 * (10 * t - 3 * (1 + t) * p ^ 2) := by
      simp only [Gc]; ring
    rw [e] at hG
    have h : 10 * t - 3 * (1 + t) * p ^ 2 = 0 := by simpa [hp0, hc, hd] using hG
    rcases hp with hp | hp
    · exact t_ne_of ht (r := 3 / 7) (by norm_num) (by linear_combination (h + 3 * (1 + t) * hp) / 7)
    · exact t_ne_of ht (r := -3 / 7) (by norm_num)
        (by linear_combination (h + 3 * (1 + t) * hp + 3 * ht) / 7)
  by_cases hd : d = 0
  · subst hd
    have e : Gc t (p * c) b c 0 2 = p * b ^ 2 * c ^ 4 * (10 * p ^ 2 - 3 * (1 + t)) := by
      simp only [Gc]; ring
    rw [e] at hG
    have h : 10 * p ^ 2 - 3 * (1 + t) = 0 := by simpa [hp0, hc, hb] using hG
    rcases hp with hp | hp
    · exact t_ne_of ht (r := 7 / 3) (by norm_num) (by linear_combination (-h + 10 * hp) / 3)
    · exact t_ne_of ht (r := 3 / 7) (by norm_num) (by linear_combination (h - 10 * hp) / 7)
  obtain ⟨q, rfl, hq0, hq⟩ := slope_of_FW hb hd hbd
  rw [Gc_two_scaled] at hG
  have hPhi : Phi t p q = 0 := by simpa [hc, hd] using hG
  have hpq : p ≠ q := by
    rintro rfl; apply hdet; ring
  exact Phi_ne ht hp hq hpq hPhi

/-- Diagonal case: `a = ±d`. -/
theorem diag_case {ζ a d : K} (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) (ha : a ≠ 0) (hd : d ≠ 0)
    (h1 : FW t a d = 0) (hz : FW t (a * ζ) d = 0) : a = d ∨ a = -d := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; exact t_ne_zero ht (by rw [← hζ]; ring)
  have ht0 := t_ne_zero ht
  unfold FW at h1 hz
  have k1 : (a ^ 2 - d ^ 2) * (a ^ 2 - t * d ^ 2) = 0 := by
    have : a * d * ((a ^ 2 - d ^ 2) * (a ^ 2 - t * d ^ 2)) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero ha hd)
    · exact h
  have k2 : (a ^ 2 * t - d ^ 2) * (a ^ 2 - d ^ 2) = 0 := by
    have : a * ζ * d * t * ((a ^ 2 * t - d ^ 2) * (a ^ 2 - d ^ 2)) = 0 := by
      linear_combination hz - a * ζ * d * a ^ 2 * (a ^ 2 * ζ ^ 2 + a ^ 2 * t - (1 + t) * d ^ 2) * hζ
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero (mul_ne_zero ha hζ0) hd) ht0)
    · exact h
  have k : a ^ 2 - d ^ 2 = 0 := by
    by_contra hne
    have e1 : a ^ 2 - t * d ^ 2 = 0 := (mul_eq_zero.mp k1).resolve_left hne
    have e2 : a ^ 2 * t - d ^ 2 = 0 := (mul_eq_zero.mp k2).resolve_right hne
    have : (2 : K) * d ^ 2 = 0 := by linear_combination -e2 + t * e1 + d ^ 2 * ht
    simp [hd] at this
  have : (a - d) * (a + d) = 0 := by linear_combination k
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- Antidiagonal case: `b = ±ζ c`. -/
theorem anti_case {ζ b c : K} (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) (hb : b ≠ 0) (hc : c ≠ 0)
    (h1 : FW t b c = 0) (hz : FW t b (c * ζ) = 0) : b = ζ * c ∨ b = -ζ * c := by
  have hζ0 : ζ ≠ 0 := by rintro rfl; exact t_ne_zero ht (by rw [← hζ]; ring)
  unfold FW at h1 hz
  have k1 : (b ^ 2 - c ^ 2) * (b ^ 2 - t * c ^ 2) = 0 := by
    have : b * c * ((b ^ 2 - c ^ 2) * (b ^ 2 - t * c ^ 2)) = 0 := by linear_combination h1
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero hb hc)
    · exact h
  have k2 : (b ^ 2 - t * c ^ 2) * (b ^ 2 + c ^ 2) = 0 := by
    have : b * c * ζ * ((b ^ 2 - t * c ^ 2) * (b ^ 2 + c ^ 2)) = 0 := by
      linear_combination hz - b * c * ζ * c ^ 2 * (t * (c ^ 2 * ζ ^ 2 + c ^ 2 * t) - (1 + t) * b ^ 2) * hζ +
        b * c * ζ * (b ^ 2 - t * c ^ 2) * c ^ 2 * ht
    rcases mul_eq_zero.mp this with h | h
    · exact absurd h (mul_ne_zero (mul_ne_zero hb hc) hζ0)
    · exact h
  have k : b ^ 2 - t * c ^ 2 = 0 := by
    by_contra hne
    have e1 : b ^ 2 - c ^ 2 = 0 := (mul_eq_zero.mp k1).resolve_right hne
    have e2 : b ^ 2 + c ^ 2 = 0 := (mul_eq_zero.mp k2).resolve_left hne
    have : (2 : K) * c ^ 2 = 0 := by linear_combination e2 - e1
    simp [hc] at this
  have : (b - ζ * c) * (b + ζ * c) = 0 := by linear_combination k - c ^ 2 * hζ
  rcases mul_eq_zero.mp this with h | h
  · left; linear_combination h
  · right; linear_combination h

/-- **Matrix classification in the `w` coordinate.** If `g = (a b; c d)` is invertible and sends
each of `∞, 0, ±1, ±ζ` to a zero of `FW`, then `g` is `w ↦ ±w` or `w ↦ ±ζ/w`. -/
theorem w_classify {ζ a b c d : K} (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) (hdet : a * d - b * c ≠ 0)
    (hi : FW t a c = 0) (h0 : FW t (a * 0 + b) (c * 0 + d) = 0)
    (h1 : FW t (a * 1 + b) (c * 1 + d) = 0) (hm1 : FW t (a * (-1) + b) (c * (-1) + d) = 0)
    (hz : FW t (a * ζ + b) (c * ζ + d) = 0) (hmz : FW t (a * (-ζ) + b) (c * (-ζ) + d) = 0) :
    (b = 0 ∧ c = 0 ∧ (a = d ∨ a = -d)) ∨ (a = 0 ∧ d = 0 ∧ (b = ζ * c ∨ b = -ζ * c)) := by
  have E := FW_subst t a b c d
  have ei : Gc t a b c d 0 = 0 := by
    rw [show Gc t a b c d 0 = FW t a c by simp only [Gc, FW]; ring]; exact hi
  have e0 : Gc t a b c d 6 = 0 := by have := E 0; rw [h0] at this; linear_combination -this
  have e1 := E 1; rw [h1] at e1
  have em1 := E (-1); rw [hm1] at em1
  have ez := E ζ; rw [hz] at ez
  have emz := E (-ζ); rw [hmz] at emz
  have hG := even_part (g1 := Gc t a b c d 1) (g2 := Gc t a b c d 2) (g3 := Gc t a b c d 3)
    (g4 := Gc t a b c d 4) (g5 := Gc t a b c d 5) hζ ht ei e0 (by linear_combination -e1) (by linear_combination -em1)
    (by linear_combination -ez) (by linear_combination -emz)
  have hG2 := (mul_eq_zero.mp hG).resolve_left (one_add_t_ne ht)
  have hbd : FW t b d = 0 := by simpa using h0
  rcases classify ht hdet hi hbd hG2 with ⟨hb, hc⟩ | ⟨ha, hd⟩
  · subst hb hc
    have ha : a ≠ 0 := by rintro rfl; simp at hdet
    have hd : d ≠ 0 := by rintro rfl; simp at hdet
    left
    exact ⟨rfl, rfl, diag_case hζ ht ha hd (by simpa using h1) (by simpa using hz)⟩
  · subst ha hd
    have hb : b ≠ 0 := by rintro rfl; simp at hdet
    have hc : c ≠ 0 := by rintro rfl; simp at hdet
    right
    exact ⟨rfl, rfl, anti_case hζ ht hb hc (by simpa using h1) (by simpa using hz)⟩

end CharZero

end Algebra

/-! ## Part 2. Branch sets in `ℙ¹(K) = OnePoint K` -/

section Projective

variable {K : Type*} [Field K] [DecidableEq K]

/-- **The six branch points** of the published model `y² = f₁₆(x)` of `X₁(16)`: `∞` (since
`deg f₁₆ = 5` is odd) and the five affine roots `0, ±i, -1 ± √2` of `f₁₆`. -/
def branchPoints (K : Type*) [Field K] : Set (OnePoint K) :=
  {p | p = ∞ ∨ ∃ x : K, p = (x : OnePoint K) ∧ f16 x = 0}

/-- The branch set in the `w` coordinate: `∞` and the roots of `w (w² - 1)(w² - t)`. -/
def BW (t : K) : Set (OnePoint K) := {p | p = ∞ ∨ ∃ w : K, p = (w : OnePoint K) ∧ fw t w = 0}

@[simp] theorem infty_mem_branchPoints : (∞ : OnePoint K) ∈ branchPoints K := Or.inl rfl

@[simp] theorem coe_mem_branchPoints (x : K) : (x : OnePoint K) ∈ branchPoints K ↔ f16 x = 0 := by
  simp [branchPoints]

@[simp] theorem infty_mem_BW (t : K) : (∞ : OnePoint K) ∈ BW t := Or.inl rfl

@[simp] theorem coe_mem_BW (t w : K) : (w : OnePoint K) ∈ BW t ↔ fw t w = 0 := by
  simp [BW]

/-- **The geometric projective stabilizer** of the branch set: Möbius maps of `ℙ¹(K)` (maps
induced by `GL₂(K)`) preserving it. Counting maps identifies scalar matrices, so this is the
stabilizer in `PGL₂(K)`. -/
def projStab (K : Type*) [Field K] [DecidableEq K] : Set (OnePoint K → OnePoint K) :=
  {φ | ∃ g : GL (Fin 2) K, g • branchPoints K = branchPoints K ∧ φ = fun p => g • p}

theorem image_cond {t : K} (g : GL (Fin 2) K) (hg : g • BW t ⊆ BW t) (w : K) (hw : fw t w = 0) :
    FW t (g 0 0 * w + g 0 1) (g 1 0 * w + g 1 1) = 0 := by
  have hm : g • (w : OnePoint K) ∈ BW t := hg (Set.smul_mem_smul_set (by simpa using hw))
  rw [smul_some_eq_ite] at hm
  split_ifs at hm with hcd
  · rw [hcd, FW_zero_right]
  · rw [coe_mem_BW] at hm
    rw [FW_div _ _ _ hcd, hm, mul_zero]

theorem infty_cond {t : K} (g : GL (Fin 2) K) (hg : g • BW t ⊆ BW t) :
    FW t (g 0 0) (g 1 0) = 0 := by
  have hm : g • (∞ : OnePoint K) ∈ BW t := hg (Set.smul_mem_smul_set (infty_mem_BW t))
  rw [smul_infty_eq_ite] at hm
  split_ifs at hm with hc
  · rw [hc, FW_zero_right]
  · rw [coe_mem_BW] at hm
    rw [FW_div _ _ _ hc, hm, mul_zero]

variable [CharZero K] {t ζ : K}

theorem fw_zero_pts (hζ : ζ ^ 2 = t) :
    fw t 0 = 0 ∧ fw t 1 = 0 ∧ fw t (-1) = 0 ∧ fw t ζ = 0 ∧ fw t (-ζ) = 0 := by
  refine ⟨by simp [fw], by simp [fw], by simp [fw], by simp [fw, hζ], by simp [fw, hζ]⟩

/-- **Stabilizer in the `w` coordinate.** -/
theorem w_cover (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) (g : GL (Fin 2) K) (hg : g • BW t ⊆ BW t) :
    (g 0 1 = 0 ∧ g 1 0 = 0 ∧ (g 0 0 = g 1 1 ∨ g 0 0 = -g 1 1)) ∨
      (g 0 0 = 0 ∧ g 1 1 = 0 ∧ (g 0 1 = ζ * g 1 0 ∨ g 0 1 = -ζ * g 1 0)) := by
  obtain ⟨f0, f1, fm1, fz, fmz⟩ := fw_zero_pts hζ
  exact w_classify hζ ht (det_ne_zero' g) (infty_cond g hg) (image_cond g hg 0 f0)
    (image_cond g hg 1 f1) (image_cond g hg (-1) fm1) (image_cond g hg ζ fz)
    (image_cond g hg (-ζ) fmz)

theorem diag_mem_iff {r : K} (hr : r ^ 2 = 1) (p : OnePoint K) :
    p ∈ BW t ↔ mk2 r 0 0 1 (by
      simp only [mul_one, mul_zero, sub_zero]; rintro rfl; simp at hr) • p ∈ BW t := by
  induction p using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite]
  | coe w =>
    rw [smul_some_eq_ite]
    simp only [mk2_00, mk2_01, mk2_10, mk2_11, zero_mul, zero_add, one_ne_zero, if_false,
      add_zero, div_one, coe_mem_BW]
    have hr0 : r ≠ 0 := by rintro rfl; simp at hr
    have : fw t (r * w) = r * fw t w := by
      unfold fw
      linear_combination (r * w * (r ^ 2 * w ^ 2 - t) * w ^ 2 + r * w * (w ^ 2 - 1) * w ^ 2) * hr
    rw [this]
    constructor
    · intro h; rw [h, mul_zero]
    · intro h; simpa [hr0] using h

theorem anti_mem_iff (ht : t ^ 2 = -1) {k : K} (hk2 : k ^ 2 = t) (p : OnePoint K) :
    p ∈ BW t ↔ mk2 0 k 1 0 (by
      simp only [mul_zero, zero_sub, mul_one, neg_ne_zero]; rintro rfl
      exact t_ne_zero ht (by rw [← hk2]; ring)) • p ∈ BW t := by
  have hk0 : k ≠ 0 := by rintro rfl; exact t_ne_zero ht (by rw [← hk2]; ring)
  have ht0 := t_ne_zero ht
  induction p using OnePoint.rec with
  | infty => simp [smul_infty_eq_ite, fw]
  | coe w =>
    rw [smul_some_eq_ite]
    by_cases hw : w = 0
    · subst hw; simp [fw]
    · simp only [mk2_00, mk2_01, mk2_10, mk2_11, one_mul, add_zero, zero_mul, zero_add, hw,
        if_false, coe_mem_BW]
      have key : w ^ 6 * fw t (k / w) = k * t * fw t w := by
        rw [← FW_div _ _ _ hw]
        subst hk2; unfold FW fw; ring
      constructor
      · intro h
        have : w ^ 6 * fw t (k / w) = 0 := by rw [key, h, mul_zero]
        simpa [hw] using this
      · intro h
        have : k * t * fw t w = 0 := by rw [← key, h, mul_zero]
        simpa [hk0, ht0] using this

/-- The coordinate change `x = t (w + 1)/(1 - w)`. -/
def P (ht : t ^ 2 = -1) : GL (Fin 2) K :=
  mk2 t t (-1) 1 (by
    have : t * 1 - t * -1 = 2 * t := by ring
    rw [this]; exact mul_ne_zero two_ne_zero (t_ne_zero ht))

theorem P_mem_iff (ht : t ^ 2 = -1) (p : OnePoint K) :
    p ∈ BW t ↔ P ht • p ∈ branchPoints K := by
  induction p using OnePoint.rec with
  | infty =>
    simp only [infty_mem_BW, true_iff]
    rw [smul_infty_eq_ite]
    simp only [P, mk2_10, mk2_00, neg_eq_zero, one_ne_zero, if_false, coe_mem_branchPoints]
    unfold f16; rw [div_neg, div_one]; linear_combination (-t * (t ^ 2 - 2 * t - 1)) * ht
  | coe w =>
    rw [smul_some_eq_ite]
    simp only [P, mk2_00, mk2_01, mk2_10, mk2_11, coe_mem_BW]
    by_cases hw : -1 * w + 1 = 0
    · simp only [hw, if_true, infty_mem_branchPoints, iff_true]
      have : w = 1 := by linear_combination -hw
      subst this; simp [fw]
    · simp only [hw, if_false, coe_mem_branchPoints]
      have hw' : -w + 1 ≠ 0 := by intro h; apply hw; linear_combination h
      have h1 := F16_W ht w 1
      rw [F16_div _ _ hw'] at h1
      have hz : (-w + 1) ^ 6 ≠ 0 := pow_ne_zero _ hw'
      have hc : (-8 : K) * t * (1 + t) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (t_ne_zero ht)) (one_add_t_ne ht)
      have e1 : (t * w + t * 1) / (-w + 1) = (t * w + t) / (-1 * w + 1) := by ring_nf
      have e2 : FW t w 1 = fw t w := by unfold FW fw; ring
      rw [e1, e2] at h1
      constructor
      · intro h0
        rw [h0, mul_zero] at h1
        have : f16 ((t * w + t) / (-1 * w + 1)) * (-w + 1) ^ 6 = 0 := by linear_combination h1
        simpa [hz] using this
      · intro h0
        rw [h0, mul_zero] at h1
        have : (-8 * t * (1 + t)) * fw t w = 0 := by linear_combination -h1
        exact (mul_eq_zero.mp this).resolve_left hc

theorem branchPoints_eq (ht : t ^ 2 = -1) : branchPoints K = P ht • BW t := by
  ext x
  rw [Set.mem_smul_set_iff_inv_smul_mem, P_mem_iff ht, smul_inv_smul]

end Projective

/-! ## Part 3. The four elements -/

section Assembly

variable {K : Type*} [Field K] [DecidableEq K] [CharZero K] {t ζ : K}

theorem ζ_ne_zero (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) : ζ ≠ 0 := by
  rintro rfl; exact t_ne_zero ht (by rw [← hζ]; ring)

/-- The four maps in the `w` coordinate: `w`, `-w`, `ζ/w`, `-ζ/w`. -/
def uMob (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) : Bool × Bool → GL (Fin 2) K
  | (false, false) => mk2 1 0 0 1 (by norm_num)
  | (false, true) => mk2 (-1) 0 0 1 (by norm_num)
  | (true, false) => mk2 0 ζ 1 0 (by
      simp only [mul_zero, zero_sub, mul_one, neg_ne_zero]; exact ζ_ne_zero hζ ht)
  | (true, true) => mk2 0 (-ζ) 1 0 (by
      simp only [mul_zero, zero_sub, mul_one, neg_ne_zero]; exact ζ_ne_zero hζ ht)

/-- The four Möbius maps in the original coordinate `x`. -/
def mob (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) (i : Bool × Bool) : OnePoint K → OnePoint K :=
  fun p => (P ht * uMob hζ ht i * (P ht)⁻¹) • p

theorem uMob_stab (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) (i : Bool × Bool) :
    uMob hζ ht i • BW t = BW t := by
  apply smul_eq_of_mem_iff
  obtain ⟨b1, b2⟩ := i
  cases b1 <;> cases b2
  · exact diag_mem_iff (by norm_num)
  · exact diag_mem_iff (by norm_num)
  · exact anti_mem_iff ht hζ
  · exact anti_mem_iff ht (by rw [neg_sq, hζ])

theorem mob_mem (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) (i : Bool × Bool) :
    mob hζ ht i ∈ projStab K := by
  refine ⟨_, ?_, rfl⟩
  rw [branchPoints_eq ht, mul_smul, mul_smul, inv_smul_smul, uMob_stab hζ ht]

theorem mob_cover (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) {φ : OnePoint K → OnePoint K}
    (hφ : φ ∈ projStab K) : ∃ i, φ = mob hζ ht i := by
  obtain ⟨g, hg, rfl⟩ := hφ
  obtain ⟨g', rfl⟩ : ∃ g', g = P ht * g' * (P ht)⁻¹ := ⟨(P ht)⁻¹ * g * P ht, by group⟩
  have hB' : (P ht)⁻¹ • branchPoints K = BW t := by rw [branchPoints_eq ht, inv_smul_smul]
  have hg' : g' • BW t = BW t := by
    rw [← hB']
    have := congrArg ((P ht)⁻¹ • ·) hg
    simpa [mul_smul] using this
  have hdet := det_ne_zero' g'
  rcases w_cover hζ ht g' hg'.subset with ⟨hb, hc, h⟩ | ⟨ha, hd, h⟩
  · have hd : g' 1 1 ≠ 0 := by intro h0; rw [h0, hb] at hdet; simp at hdet
    rcases h with h | h
    · refine ⟨(false, false), funext fun p => ?_⟩
      simp only [mob, mul_smul]
      rw [act_diag g' hb hc hd]
      congr 2
      dsimp only [uMob]
      exact mk2_eq (by rw [h, div_self hd]) rfl rfl rfl
    · refine ⟨(false, true), funext fun p => ?_⟩
      simp only [mob, mul_smul]
      rw [act_diag g' hb hc hd]
      congr 2
      dsimp only [uMob]
      exact mk2_eq (by rw [h, neg_div, div_self hd]) rfl rfl rfl
  · have hc : g' 1 0 ≠ 0 := by intro h0; rw [h0, ha] at hdet; simp at hdet
    rcases h with h | h
    · refine ⟨(true, false), funext fun p => ?_⟩
      simp only [mob, mul_smul]
      rw [act_anti g' ha hd hc]
      congr 2
      dsimp only [uMob]
      exact mk2_eq rfl (by rw [h, mul_div_assoc, div_self hc, mul_one]) rfl rfl
    · refine ⟨(true, true), funext fun p => ?_⟩
      simp only [mob, mul_smul]
      rw [act_anti g' ha hd hc]
      congr 2
      dsimp only [uMob]
      exact mk2_eq rfl (by rw [h, mul_div_assoc, div_self hc, mul_one]) rfl rfl

theorem mob_injective (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) : Function.Injective (mob hζ ht) := by
  have hζ0 := ζ_ne_zero hζ ht
  have hz1 : ζ ≠ 1 := by
    rintro rfl; exact t_ne_of ht (r := 1) (by norm_num) (by rw [← hζ]; ring)
  have hzm1 : ζ ≠ -1 := by
    rintro rfl; exact t_ne_of ht (r := 1) (by norm_num) (by rw [← hζ]; ring)
  have hzz : ζ ≠ -ζ := by
    intro h; apply hζ0; linear_combination h / 2
  have h1m : (1 : K) ≠ -1 := by norm_num
  have hmz1 : -ζ ≠ 1 := by intro h; apply hzm1; linear_combination -h
  intro i i' h
  have h1' := congrFun h (P ht • ((1 : K) : OnePoint K))
  simp only [mob, mul_smul, inv_smul_smul, smul_left_cancel_iff] at h1'
  obtain ⟨b1, b2⟩ := i
  obtain ⟨b1', b2'⟩ := i'
  cases b1 <;> cases b2 <;> cases b1' <;> cases b2' <;> first
    | rfl
    | (simp only [uMob] at h1'
       rw [smul_some_eq_ite, smul_some_eq_ite] at h1'
       simp at h1'
       first
        | exact absurd h1' h1m | exact absurd h1'.symm h1m
        | exact absurd h1' hz1 | exact absurd h1'.symm hz1
        | exact absurd h1' hzm1 | exact absurd h1'.symm hzm1
        | exact absurd h1' hzz | exact absurd h1'.symm hzz
        | exact absurd h1' hmz1 | exact absurd h1'.symm hmz1)

theorem projStab_eq (hζ : ζ ^ 2 = t) (ht : t ^ 2 = -1) :
    projStab K = Set.range (mob hζ ht) := by
  ext φ
  constructor
  · intro hφ
    obtain ⟨i, rfl⟩ := mob_cover hζ ht hφ
    exact ⟨i, rfl⟩
  · rintro ⟨i, rfl⟩
    exact mob_mem hζ ht i

/-! ### Lifting to the model `y² = F₁₆(x, z)` (weighted projective, weights `1, 3, 1`) -/

theorem FW_neg (u v : K) : FW t (-u) v = -FW t u v := by unfold FW; ring

theorem FW_anti {k : K} (hk : k ^ 2 = t) (u v : K) : FW t (k * v) u = k * t * FW t u v := by
  subst hk; unfold FW; ring

/-- **Lift to the model.** If `FW(u', v') = κ · FW(u, v)` and `μ² = κ`, then
`(x, z, y) ↦ (t(u'+v'), v'-u', μ y)` maps model points to model points. This applies to the
four maps with `κ = 1, -1, ζ t, -ζ t` (`FW_neg`, `FW_anti`), so each of the four branch-set
symmetries lifts (twice, via `±μ`) to `y² = F₁₆(x, z)`. -/
theorem model_lift (ht : t ^ 2 = -1) {u v u' v' κ μ y : K}
    (hFW : FW t u' v' = κ * FW t u v) (hμ : μ ^ 2 = κ)
    (hy : y ^ 2 = F16 (t * u + t * v) (-u + v)) :
    (μ * y) ^ 2 = F16 (t * u' + t * v') (-u' + v') := by
  rw [F16_W ht] at hy ⊢
  rw [hFW, mul_pow, hμ, hy]; ring

end Assembly

/-- **Endpoint.** Over every algebraically closed field `K` of characteristic zero, the group of
Möbius transformations of `ℙ¹(K)` preserving the six branch points (`∞` and the roots of
`x⁵ + 2x⁴ + 2x² - x`) of the published model `y² = x (x² + 1)(x² + 2x - 1)` of `X₁(16)` has
exactly four elements. -/
theorem result (K : Type*) [Field K] [DecidableEq K] [CharZero K] [IsAlgClosed K] :
    (projStab K).ncard = 4 := by
  obtain ⟨ζ, hζ4⟩ := IsAlgClosed.exists_pow_nat_eq (-1 : K) (by norm_num : 0 < 4)
  have ht : (ζ ^ 2) ^ 2 = -1 := by rw [← pow_mul]; exact hζ4
  rw [projStab_eq (t := ζ ^ 2) rfl ht, Set.ncard_range_of_injective (mob_injective rfl ht)]
  simp

end Paper60.IndependentWork.X16Hyperelliptic
