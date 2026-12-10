import Mathlib

/-! # Harrison's canonical model of `X₀(108)` and his involution (Theorem 4.4)

The 28 quadrics `q₁,…,q₂₈` of Harrison, *A new automorphism of X₀(108)*, §4 (in the coordinates
`x₁,…,x₁₀`, the `i`-th coordinate being `x i` with `i` counted from `0`), and the involution `σ`
of Theorem 4.4 with `z² = -3`, `c³ = 2`.  Here we only certify the finite algebra:

* `σ` is a linear involution (`sigma_sigma`);
* `σ` maps each quadric to an explicit linear combination of the 28 quadrics
  (`quadric_comp`), hence preserves the common zero locus (`sigma_mem_variety`).

The comparison of this model with the actual curve `X₀(108)` is in other modules. -/

namespace Paper60.Exceptional108

noncomputable section

section Defs

/-- The 28 quadrics, `q j x` being Harrison's `j`-th polynomial (`j : Fin 28`, from `0`). -/
def q {R : Type*} [CommRing R] (x : Fin 10 → R) : Fin 28 → R :=
  let x1 := x 0; let x2 := x 1; let x3 := x 2; let x4 := x 3; let x5 := x 4
  let x6 := x 5; let x7 := x 6; let x8 := x 7; let x9 := x 8; let x10 := x 9
  ![x3 * x4 + x6 * x9 - x5 * x10, x1 * x2 - x6 * x9 - x5 * x10, x2 * x6 - x3 * x7 + x1 * x10,
    x4 * x5 - x1 * x8 + x6 * x10, x1 * x8 - x3 * x9 + x6 * x10, x4 * x6 + x1 * x7 - x3 * x10,
    x4 * x7 - 2 * x8 * x9 + x2 * x10, x3 * x7 - 2 * x5 * x8 + x1 * x10,
    x2 * x5 - 2 * x3 * x8 + x1 * x9, x2 * x5 - 2 * x6 * x7 - x1 * x9,
    x2 * x4 + x7 * x9 - 2 * x8 * x10, x1 * x7 - 2 * x5 * x9 + x3 * x10,
    x2 * x3 - x5 * x7 - 2 * x6 * x8, x2 * x3 + x1 * x4 - 2 * x5 * x7,
    x7 ^ 2 - x2 * x8 - x4 * x9 + x10 ^ 2, x1 ^ 2 - x3 ^ 2 + 2 * x5 * x6,
    3 * x1 * x5 - 2 * x4 * x8 - x2 * x9, 3 * x6 ^ 2 - x7 ^ 2 + x10 ^ 2,
    3 * x1 * x3 - x7 * x9 - 2 * x8 * x10, 3 * x1 * x6 + x4 * x7 - x2 * x10,
    3 * x3 * x6 - x2 * x7 + x4 * x10, 3 * x3 * x5 - x7 ^ 2 - x2 * x8 - x10 ^ 2,
    3 * x1 ^ 2 - x4 ^ 2 - 2 * x9 * x10, x2 ^ 2 - 3 * x3 ^ 2 + 2 * x9 * x10,
    x2 ^ 2 + x4 ^ 2 - 4 * x7 * x8 + 2 * x9 * x10, x2 * x7 - 4 * x8 ^ 2 + 2 * x9 ^ 2 + x4 * x10,
    x4 * x8 + x2 * x9 - 2 * x7 * x10, 3 * x5 ^ 2 - x2 * x7 - x9 ^ 2 - x4 * x10]

/-- The common zero locus of the 28 quadrics. -/
def variety : Set (Fin 10 → ℂ) := {x | ∀ j, q x j = 0}

/-- Harrison's involution with `1/z = -z/3` and `1/c = c²/2` written polynomially:
`[x₁ : z x₃ : x₂/z : x₄ : (c/z) x₇ : (c²/z) x₈ : (z/c) x₅ : (z/c²) x₆ : -c x₁₀ : -x₉/c]`. -/
def sigma (z c : ℂ) (x : Fin 10 → ℂ) : Fin 10 → ℂ :=
  ![x 0, z * x 2, (-z / 3) * x 1, x 3, (c * (-z / 3)) * x 6, (c ^ 2 * (-z / 3)) * x 7,
    (z * (c ^ 2 / 2)) * x 4, (z * (c / 2)) * x 5, -c * x 9, -(c ^ 2 / 2) * x 8]

/-- Theorem 4.4 verbatim, with honest inverses. -/
def sigmaLit (z c : ℂ) (x : Fin 10 → ℂ) : Fin 10 → ℂ :=
  ![x 0, z * x 2, (1 / z) * x 1, x 3, (c / z) * x 6, (c ^ 2 / z) * x 7, (z / c) * x 4,
    (z / c ^ 2) * x 5, -c * x 9, -(1 / c) * x 8]

end Defs

section Algebra

variable {z c : ℂ} (hz : z ^ 2 = -3) (hc : c ^ 3 = 2)

include hz hc

theorem sigma_eq_sigmaLit (x : Fin 10 → ℂ) : sigma z c x = sigmaLit z c x := by
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hz
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have wz : z * (-z / 3) = 1 := by linear_combination (-1 / 3 : ℂ) * hz
  have wc : c * (c ^ 2 / 2) = 1 := by linear_combination (1 / 2 : ℂ) * hc
  have ce : (1 / z : ℂ) = -z / 3 := by
    rw [one_div]; exact (eq_inv_of_mul_eq_one_right wz).symm
  have cf : (1 / c : ℂ) = c ^ 2 / 2 := by
    rw [one_div]; exact (eq_inv_of_mul_eq_one_right wc).symm
  have ca : (c / z : ℂ) = c * (-z / 3) := by rw [div_eq_mul_one_div, ce]
  have cb : (c ^ 2 / z : ℂ) = c ^ 2 * (-z / 3) := by rw [div_eq_mul_one_div, ce]
  have cc : (z / c : ℂ) = z * (c ^ 2 / 2) := by rw [div_eq_mul_one_div, cf]
  have cd : (z / c ^ 2 : ℂ) = z * (c / 2) := by
    rw [div_eq_mul_one_div, one_div, ← inv_pow, ← one_div, cf]
    linear_combination (z * c / 4) * hc
  unfold sigma sigmaLit
  rw [ca, cb, cc, cd, ce, cf]

/-- The explicit linear combination of the quadrics that `σ` produces, from the hand
computation: `q_j ∘ σ = img j`. -/
def img (z c : ℂ) (x : Fin 10 → ℂ) : Fin 28 → ℂ :=
  let Q := q x
  let w := -z / 3
  ![w * Q 10, -w * Q 18, -(c ^ 2 / 2) * Q 8, (c * w / 2) * (Q 19 + Q 6),
    (c * w / 2) * (Q 6 - Q 19), -(c ^ 2 * w / 2) * Q 16, (z * c ^ 2 / 2) * (Q 3 + Q 4),
    (c ^ 2 / 2) * Q 9, -c * Q 2, c * Q 7, z * Q 0, -(c ^ 2 * w / 2) * (Q 16 + 2 * Q 26),
    Q 12, Q 13, (c / 2) * (Q 20 - Q 27), (1 / 3) * (Q 22 + Q 24), -(z * c) * Q 5,
    (c / 2) * (Q 25 + Q 27), -z * Q 1, (z * c ^ 2 / 2) * (Q 3 - Q 4),
    (c ^ 2 / 2) * (Q 21 + Q 14), (c / 2) * (Q 20 + Q 27), Q 22, Q 23, 3 * Q 15 - Q 22,
    (c ^ 2 / 2) * (2 * Q 17 - Q 21 + Q 14), (z * c / 2) * (Q 5 - Q 11),
    (c ^ 2 / 2) * (Q 21 - Q 14)]

set_option maxHeartbeats 2000000 in
theorem quadric_comp (x : Fin 10 → ℂ) (j : Fin 28) :
    q (sigma z c x) j = img z c x j := by
  have hc4 : c ^ 4 = 2 * c := by linear_combination c * hc
  fin_cases j <;> simp [q, img, sigma] <;> ring_nf <;>
    simp only [hz, hc, hc4] <;> ring_nf

theorem sigma_mem_variety {x : Fin 10 → ℂ} (hx : x ∈ variety) : sigma z c x ∈ variety := by
  intro j
  rw [quadric_comp hz hc]
  have hq : q x = 0 := funext hx
  fin_cases j <;> simp [img, hq]

theorem sigma_sigma (x : Fin 10 → ℂ) : sigma z c (sigma z c x) = x := by
  have hz3 : z ^ 3 = -3 * z := by linear_combination z * hz
  have hc4 : c ^ 4 = 2 * c := by linear_combination c * hc
  funext i
  fin_cases i <;> simp [sigma] <;> ring_nf <;>
    (try simp only [hz, hz3, hc, hc4]) <;> ring_nf

end Algebra

end

end Paper60.Exceptional108
