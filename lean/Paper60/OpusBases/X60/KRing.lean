import Mathlib

/-! # Exact arithmetic in `ℤ[√5][√−3]` for X₀(60)

The twelve branch points of `X₀(60) → X₀(60)/w₁₅` have coordinates in `ℚ(√−3, √5)`. We compute
with them exactly in `K = ℤ[√5][√−3]`, implemented as the quadratic algebra
`QuadraticAlgebra (QuadraticAlgebra ℤ 5 0) (-3) 0`: the element `⟨⟨a, b⟩, ⟨c, d⟩⟩` is
`a + b√5 + (c + d√5)√−3`. Equality in `K` is decidable, so the kernel checks identities by
`decide`.

* `evalC : K →+* ℂ` sends `√5 ↦ √5` and `√−3 ↦ i√3`; it is injective (`evalC_injective`), since
  `√5` is irrational.
* `evalP : K →+* ZMod 1009` sends `√5 ↦ 244` and `√−3 ↦ 260` (`244² = 5`, `260² = −3`).

An identity of complex numbers that are images of elements of `K` therefore holds in `K`, and then
modulo `1009`.
-/

namespace Paper60.OpusBases.X60

/-- `ℤ[√5]`. -/
abbrev Z5 := QuadraticAlgebra ℤ 5 0

/-- `ℤ[√5][√−3]`. -/
abbrev K := QuadraticAlgebra Z5 (-3) 0

/-- `√5 ∈ ℂ`. -/
noncomputable def s5 : ℂ := (Real.sqrt 5 : ℂ)

/-- `√−3 = i√3 ∈ ℂ`. -/
noncomputable def s3 : ℂ := Complex.I * (Real.sqrt 3 : ℂ)

theorem s5_sq : s5 ^ 2 = 5 := by
  simp only [s5, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

theorem s3_sq : s3 ^ 2 = -3 := by
  simp only [s3, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  norm_num

section ev

variable {A : Type*} [CommRing A] (u5 u3 : A)

/-- Evaluation at `√5 ↦ u5`, `√−3 ↦ u3`. -/
def evK (x : K) : A :=
  ((x.re.re : A) + (x.re.im : A) * u5) + ((x.im.re : A) + (x.im.im : A) * u5) * u3

variable {u5 u3}

theorem evK_mul (h5 : u5 ^ 2 = 5) (h3 : u3 ^ 2 = -3) (x y : K) :
    evK u5 u3 (x * y) = evK u5 u3 x * evK u5 u3 y := by
  obtain ⟨⟨a, b⟩, ⟨c, d⟩⟩ := x
  obtain ⟨⟨a', b'⟩, ⟨c', d'⟩⟩ := y
  simp only [evK, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, QuadraticAlgebra.re_add,
    QuadraticAlgebra.im_add, QuadraticAlgebra.re_neg, QuadraticAlgebra.im_neg,
    QuadraticAlgebra.re_ofNat, QuadraticAlgebra.im_ofNat, zero_mul, mul_zero, add_zero, neg_mul]
  push_cast
  linear_combination (-((b : A) * b' + ((b : A) * d' + (d : A) * b') * u3) + 3 * (d : A) * d') *
      h5 + (-((c : A) * c' + ((c : A) * d' + (d : A) * c') * u5) - (d : A) * d' * u5 ^ 2) * h3

/-- The ring homomorphism `K → A` with `√5 ↦ u5`, `√−3 ↦ u3`. -/
def evRing (h5 : u5 ^ 2 = 5) (h3 : u3 ^ 2 = -3) : K →+* A where
  toFun := evK u5 u3
  map_one' := by simp [evK, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' := evK_mul h5 h3
  map_zero' := by simp [evK]
  map_add' x y := by
    simp only [evK, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]
    ring

theorem evRing_apply (h5 : u5 ^ 2 = 5) (h3 : u3 ^ 2 = -3) (x : K) :
    evRing h5 h3 x = evK u5 u3 x := rfl

end ev

/-- The complex embedding of `K`. -/
noncomputable def evalC : K →+* ℂ := evRing s5_sq s3_sq

theorem evalC_apply (x : K) : evalC x = evK s5 s3 x := rfl

/-- Reduction modulo the prime `𝔭 = (1009, √5 − 244, √−3 − 260)`. -/
def evalP : K →+* ZMod 1009 := evRing (u5 := (244 : ZMod 1009)) (u3 := 260) (by decide) (by decide)

theorem evalP_apply (x : K) : evalP x = evK (244 : ZMod 1009) 260 x := rfl

/-- `a + b√5 = 0` with integers `a`, `b` forces `a = b = 0`. -/
theorem int_add_mul_sqrt5 {a b : ℤ} (h : (a : ℝ) + b * Real.sqrt 5 = 0) : a = 0 ∧ b = 0 := by
  have hirr : Irrational (Real.sqrt 5) := by
    have := Nat.prime_five.irrational_sqrt
    exact_mod_cast this
  by_cases hb : b = 0
  · subst hb
    simp only [Int.cast_zero, zero_mul, add_zero, Int.cast_eq_zero] at h
    exact ⟨h, rfl⟩
  · exact absurd h ((hirr.intCast_mul hb).intCast_add a).ne_zero

theorem evalC_injective : Function.Injective evalC := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨⟨a, b⟩, ⟨c, d⟩⟩ h
  rw [evalC_apply, evK] at h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [s5, s3] at hre him
  obtain ⟨rfl, rfl⟩ := int_add_mul_sqrt5 hre
  obtain ⟨rfl, rfl⟩ := int_add_mul_sqrt5 him
  rfl

end Paper60.OpusBases.X60
