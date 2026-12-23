import Mathlib

/-! # Exact arithmetic in `ℤ[√5]` and the constants `√5`, `√−2`

`Z5 = QuadraticAlgebra ℤ 5 0`: the element `⟨a, b⟩` is `a + b√5`. Equality in `Z5` is decidable,
so the kernel checks identities by `decide`. `ev5 : Z5 →+* ℂ` sends `√5 ↦ s5 = √5`; it is injective
(`ev5_injective`) since `√5` is irrational. `s2 = i√2` is a square root of `−2`. -/

namespace Paper60.OpusBases.X98

/-- `ℤ[√5]`. -/
abbrev Z5 := QuadraticAlgebra ℤ 5 0

/-- `√5 ∈ ℂ`. -/
noncomputable def s5 : ℂ := (Real.sqrt 5 : ℂ)

/-- `√−2 = i√2 ∈ ℂ`. -/
noncomputable def s2 : ℂ := Complex.I * (Real.sqrt 2 : ℂ)

theorem s5_sq : s5 ^ 2 = 5 := by
  simp only [s5, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 5)]
  norm_num

theorem s2_sq : s2 ^ 2 = -2 := by
  simp only [s2, mul_pow, Complex.I_sq, ← Complex.ofReal_pow,
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

theorem s5_ne : s5 ≠ 0 := by
  intro h
  have := s5_sq
  rw [h] at this
  norm_num at this

theorem s2_ne : s2 ≠ 0 := by
  intro h
  have := s2_sq
  rw [h] at this
  norm_num at this

/-- Evaluation `a + b√5 ↦ a + b s5`. -/
noncomputable def ev5f (x : Z5) : ℂ := (x.re : ℂ) + (x.im : ℂ) * s5

/-- The complex embedding of `ℤ[√5]`. -/
noncomputable def ev5 : Z5 →+* ℂ where
  toFun := ev5f
  map_one' := by simp [ev5f, QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    obtain ⟨a, b⟩ := x
    obtain ⟨c, d⟩ := y
    simp only [ev5f, QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul, zero_mul, add_zero]
    push_cast
    linear_combination (-(b : ℂ) * d) * s5_sq
  map_zero' := by simp [ev5f]
  map_add' x y := by
    simp only [ev5f, QuadraticAlgebra.re_add, QuadraticAlgebra.im_add, Int.cast_add]
    ring

theorem ev5_apply (x : Z5) : ev5 x = (x.re : ℂ) + (x.im : ℂ) * s5 := rfl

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

theorem ev5_injective : Function.Injective ev5 := by
  rw [injective_iff_map_eq_zero]
  rintro ⟨a, b⟩ h
  rw [ev5_apply] at h
  have hre := congrArg Complex.re h
  simp [s5] at hre
  obtain ⟨rfl, rfl⟩ := int_add_mul_sqrt5 hre
  rfl

theorem ev5_ne {x : Z5} (hx : x ≠ 0) : ev5 x ≠ 0 :=
  (map_ne_zero_iff _ ev5_injective).mpr hx

end Paper60.OpusBases.X98
