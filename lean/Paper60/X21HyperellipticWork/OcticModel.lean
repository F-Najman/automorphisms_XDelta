import Mathlib.FieldTheory.Separable
import Mathlib.Tactic.ComputeDegree
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-! The hyperelliptic octic of `X_{±1,±8}(21)` in `logs/models/t4.log` and the explicit Möbius
change of coordinates relating it to the model `y² = x⁷ + 69x⁴ + 1008x` of
`NextCountsWork/L21Curve.lean`.

Let `a² - a + 1 = 0`, `ā = 1 - a`, `c³ = 24 - 36a` and `μ² (24 - 36a) = c⁷`. If
`y² = x⁷ + 69x⁴ + 1008x` and `t = x / c`, then `X = (a - ā t) / (1 - t)` and
`Y = y / (μ (1 - t)⁴)` satisfy `Y² = X⁸ - 8X⁷ + 22X⁶ - 24X⁵ + 11X⁴ + 4X³ - 6X² + 1`.
The two roots `a, ā` of `X² - X + 1` go to `0` and `∞`, and the sextic factor goes to
`(x³ + 21)(x³ + 48)`. -/

namespace Paper60.X21HyperellipticWork.OcticModel

open Polynomial

variable {K : Type*}

/-- The octic in `logs/models/t4.log` (the paper's model of `X_{±1,±8}(21)`). -/
def f21 [CommRing K] (x : K) : K :=
  x ^ 8 - 8 * x ^ 7 + 22 * x ^ 6 - 24 * x ^ 5 + 11 * x ^ 4 + 4 * x ^ 3 - 6 * x ^ 2 + 1

noncomputable def f21Poly (K : Type*) [CommRing K] : K[X] := f21 X

/-- The septic of `NextCountsWork/L21Curve.lean`. -/
def g21 [CommRing K] (x : K) : K := x ^ 7 + 69 * x ^ 4 + 1008 * x

/-- The homogeneous octic. -/
def F21 [CommRing K] (u v : K) : K :=
  u ^ 8 - 8 * u ^ 7 * v + 22 * u ^ 6 * v ^ 2 - 24 * u ^ 5 * v ^ 3 + 11 * u ^ 4 * v ^ 4 +
    4 * u ^ 3 * v ^ 5 - 6 * u ^ 2 * v ^ 6 + v ^ 8

theorem f21Poly_natDegree [Field K] : (f21Poly K).natDegree = 8 := by
  unfold f21Poly f21
  compute_degree!

theorem eval_f21Poly [CommRing K] (x : K) : (f21Poly K).eval x = f21 x := by
  simp [f21Poly, f21]

theorem aeval_f21Poly {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] (x : A) :
    aeval x (f21Poly R) = f21 x := by
  simp only [f21Poly, f21, map_add, map_sub, map_pow, map_mul, map_one, map_ofNat, aeval_X]

/-- The Euclidean algorithm certificate for the octic and its derivative. -/
theorem f21Poly_separable [Field K] [CharZero K] : (f21Poly K).Separable := by
  have hd : (f21Poly K).derivative = 8 * X ^ 7 - 56 * X ^ 6 + 132 * X ^ 5 - 120 * X ^ 4 +
      44 * X ^ 3 + 12 * X ^ 2 - 12 * X := by
    simp only [f21Poly, f21, derivative_add, derivative_sub, derivative_X_pow, derivative_mul,
      derivative_one, derivative_ofNat, Nat.cast_ofNat, map_ofNat]
    ring
  let a : K[X] := 13032 * X ^ 6 - 82064 * X ^ 5 + 157508 * X ^ 4 - 85932 * X ^ 3 +
    14136 * X ^ 2 + 26640 * X + 588
  let b : K[X] := -1629 * X ^ 7 + 11887 * X ^ 6 - 27503 * X ^ 5 + 19930 * X ^ 4 -
    4383 * X ^ 3 - 9041 * X ^ 2 + 3104 * X + 2220
  have h : a * f21Poly K + b * (f21Poly K).derivative = 588 := by
    rw [hd]
    unfold a b f21Poly f21
    ring
  refine ⟨C (588 : K)⁻¹ * a, C (588 : K)⁻¹ * b, ?_⟩
  rw [mul_assoc, mul_assoc, ← mul_add, h, ← map_ofNat C 588, ← C_mul]
  norm_num

theorem f21Poly_squarefree [Field K] [CharZero K] : Squarefree (f21Poly K) :=
  f21Poly_separable.squarefree

theorem F21_div [Field K] (u v : K) (hv : v ≠ 0) : F21 u v = v ^ 8 * f21 (u / v) := by
  unfold F21 f21
  field_simp

/-- The Möbius map `t ↦ (a - ā t) / (1 - t)` carries the octic to `κ t (t³ - u₁)(t³ - u₂)`. -/
theorem F21_mobius [CommRing K] {a : K} (ha : a ^ 2 - a + 1 = 0) (t : K) :
    28 * F21 (a - (1 - a) * t) (1 - t) =
      (24 - 36 * a) * (t * (4 * t ^ 3 + 3 * a - 1) * (7 * t ^ 3 + 12 * a - 4)) := by
  unfold F21
  linear_combination (28 * a ^ 6 * t ^ 8 + 224 * a ^ 6 * t ^ 7 + 28 * a ^ 5 * t ^ 8 +
    784 * a ^ 6 * t ^ 6 - 168 * a ^ 4 * t ^ 8 + 1568 * a ^ 6 * t ^ 5 - 784 * a ^ 5 * t ^ 6 -
    896 * a ^ 4 * t ^ 7 - 84 * a ^ 3 * t ^ 8 + 1960 * a ^ 6 * t ^ 4 - 3136 * a ^ 5 * t ^ 5 -
    1456 * a ^ 4 * t ^ 6 + 336 * a ^ 3 * t ^ 7 + 392 * a ^ 2 * t ^ 8 + 1568 * a ^ 6 * t ^ 3 -
    5880 * a ^ 5 * t ^ 4 + 672 * a ^ 4 * t ^ 5 + 2128 * a ^ 3 * t ^ 6 + 672 * a ^ 2 * t ^ 7 -
    196 * a * t ^ 8 + 784 * a ^ 6 * t ^ 2 - 6272 * a ^ 5 * t ^ 3 + 5600 * a ^ 4 * t ^ 4 +
    2576 * a ^ 3 * t ^ 5 - 728 * a ^ 2 * t ^ 6 + 448 * a * t ^ 7 + 28 * t ^ 8 +
    224 * a ^ 6 * t - 3920 * a ^ 5 * t ^ 2 + 8512 * a ^ 4 * t ^ 3 - 1400 * a ^ 3 * t ^ 4 -
    1456 * a ^ 2 * t ^ 5 + 840 * a * t ^ 6 - 672 * t ^ 7 + 28 * a ^ 6 - 1344 * a ^ 5 * t +
    6384 * a ^ 4 * t ^ 2 - 5264 * a ^ 3 * t ^ 3 + 1008 * a ^ 2 * t ^ 4 - 1008 * a * t ^ 5 -
    168 * t ^ 6 - 196 * a ^ 5 + 2464 * a ^ 4 * t - 4144 * a ^ 3 * t ^ 2 + 2464 * a ^ 2 * t ^ 3 -
    1288 * a * t ^ 4 + 112 * t ^ 5 + 392 * a ^ 4 - 1232 * a ^ 3 * t + 840 * a ^ 2 * t ^ 2 -
    224 * a * t ^ 3 + 860 * t ^ 4 - 84 * a ^ 3 - 336 * a ^ 2 * t - 728 * a * t ^ 2 -
    672 * t ^ 3 - 168 * a ^ 2 + 736 * a * t + 616 * t ^ 2 + 28 * a - 320 * t + 28) * ha

/-- The scaling `x = c t` with `c³ = 24 - 36a` carries `t (t³ - u₁)(t³ - u₂)` to the septic. -/
theorem septic_scaling [CommRing K] {a c : K} (ha : a ^ 2 - a + 1 = 0)
    (hc : c ^ 3 = 24 - 36 * a) (t : K) :
    c ^ 7 * (t * (4 * t ^ 3 + 3 * a - 1) * (7 * t ^ 3 + 12 * a - 4)) = 28 * g21 (c * t) := by
  unfold g21
  linear_combination (69 * a * c ^ 4 * t ^ 4 - 23 * c ^ 4 * t ^ 4 + 12 * a * c ^ 4 * t -
      32 * c ^ 4 * t + 1008 * a * c * t - 336 * c * t) * hc +
    (36 * c ^ 7 * t - 2484 * c ^ 4 * t ^ 4 - 432 * c ^ 4 * t - 36288 * c * t) * ha

/-- The Möbius coordinate of the paper's octic. -/
def octicX [Field K] (a c x : K) : K := (a - (1 - a) * (x / c)) / (1 - x / c)

/-- The square root of the paper's octic. -/
def octicY [Field K] (c μ x y : K) : K := y / (μ * (1 - x / c) ^ 4)

/-- **The change of coordinates.** A point of `y² = x⁷ + 69x⁴ + 1008x` gives a point of the
paper's octic model. -/
theorem octic_relation [Field K] [CharZero K] {a c μ x y : K} (ha : a ^ 2 - a + 1 = 0)
    (hc : c ^ 3 = 24 - 36 * a) (hμ : μ ^ 2 * (24 - 36 * a) = c ^ 7) (hc0 : c ≠ 0)
    (hμ0 : μ ≠ 0) (h1 : 1 - x / c ≠ 0) (hy : y ^ 2 = g21 x) :
    octicY c μ x y ^ 2 = f21 (octicX a c x) := by
  obtain ⟨t, rfl⟩ : ∃ t, x = c * t := ⟨x / c, by field_simp⟩
  have ht : c * t / c = t := mul_div_cancel_left₀ t hc0
  rw [ht] at h1
  unfold octicY octicX
  rw [ht]
  have hA := F21_div (a - (1 - a) * t) (1 - t) h1
  have hB := F21_mobius ha t
  have hC := septic_scaling ha hc t
  rw [← hy] at hC
  have h8 : (1 - t) ^ 8 ≠ 0 := pow_ne_zero _ h1
  have hc7 : c ^ 7 ≠ 0 := pow_ne_zero _ hc0
  rw [div_pow, mul_pow, ← pow_mul, div_eq_iff (mul_ne_zero (pow_ne_zero _ hμ0) h8)]
  apply mul_left_cancel₀ (mul_ne_zero (by norm_num : (28 : K) ≠ 0) hc7)
  linear_combination (-c ^ 7) * hC - c ^ 7 *
      (t * (4 * t ^ 3 + 3 * a - 1) * (7 * t ^ 3 + 12 * a - 4)) * hμ -
    μ ^ 2 * c ^ 7 * hB + 28 * c ^ 7 * μ ^ 2 * hA

/-- The Möbius coordinate determines `x`: `x/c = (X - a) / (X - ā)` with `X - ā ≠ 0`. -/
theorem recover_x [Field K] [CharZero K] {a c x : K} (ha : a ^ 2 - a + 1 = 0)
    (h1 : 1 - x / c ≠ 0) :
    octicX a c x - (1 - a) ≠ 0 ∧
      x / c = (octicX a c x - a) / (octicX a c x - (1 - a)) := by
  have hX : (octicX a c x - (1 - a)) * (1 - x / c) = 2 * a - 1 := by
    unfold octicX
    field_simp
    ring
  have h2 : 2 * a - 1 ≠ 0 := by
    intro h
    have h3 : (2 * a - 1) ^ 2 = -3 := by linear_combination 4 * ha
    rw [h] at h3
    norm_num at h3
  have hne : octicX a c x - (1 - a) ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at hX
    exact h2 hX.symm
  refine ⟨hne, ?_⟩
  rw [eq_div_iff hne]
  unfold octicX
  field_simp
  ring

end Paper60.X21HyperellipticWork.OcticModel
