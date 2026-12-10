import Paper60.Level63QuotientPencil

/-! Arithmetic of the degree-eight coefficient field and the common multipliers of the two
degree-six sections. -/

namespace Paper60.Level63.QuotientPencil

open CanonicalGenerators CanonicalOrbit
open scoped BigOperators

abbrev Coeff8 := Fin 8 → ℚ

/-- Store the eight coefficients eagerly so subsequent products reuse their values. -/
def cacheCoeffs (a : Coeff8) : Coeff8 :=
  let v := Vector.ofFn a
  fun i ↦ v.get i

@[simp] theorem cacheCoeffs_eq (a : Coeff8) : cacheCoeffs a = a := by
  funext i
  simp [cacheCoeffs]

/-- Multiply by the distinguished root, reducing the only excess term using its monic
equation. -/
def shift (a : Coeff8) : Coeff8 :=
  cacheCoeffs ![-a 7, a 0 + 3*a 7, a 1 - 4*a 7, a 2 + 3*a 7,
    a 3 - 3*a 7, a 4 + 3*a 7, a 5 - 4*a 7, a 6 + 3*a 7]

def coeffMul (a b : Coeff8) : Coeff8 :=
  let powers := Vector.ofFn fun i : Fin 8 ↦ (shift^[i.val] b)
  cacheCoeffs fun r ↦ ∑ i : Fin 8, a i * (powers.get i) r

def coeffOfRat (a : ℚ) : Coeff8 := fun r ↦ if r = 0 then a else 0

def coeffEval {K : Type*} [Field K] [CharZero K] (t : K) (a : Coeff8) : K :=
  ∑ r : Fin 8, (a r : K) * t ^ r.val

theorem coeffEval_shift {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : rootEquation t) (a : Coeff8) : coeffEval t (shift a) = t * coeffEval t a := by
  have hr : t ^ 8 = 3*t^7 - 4*t^6 + 3*t^5 - 3*t^4 + 3*t^3 - 4*t^2 + 3*t - 1 := by
    unfold rootEquation at ht
    linear_combination ht
  simp [coeffEval, shift, Fin.sum_univ_succ]
  linear_combination - (a 7 : K) * hr

theorem coeffEval_coeffMul {K : Type*} [Field K] [CharZero K] (t : K)
    (ht : rootEquation t) (a b : Coeff8) : coeffEval t (coeffMul a b) = coeffEval t a * coeffEval t b := by
  have hi (n : ℕ) : coeffEval t ((shift^[n]) b) = t^n * coeffEval t b := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', coeffEval_shift t ht, ih, pow_succ']
      ring
  simp only [coeffMul, cacheCoeffs_eq, Vector.get_ofFn]
  simp only [coeffEval, Rat.cast_sum, Rat.cast_mul, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  have h := hi (i : ℕ)
  unfold coeffEval at h
  simp_rw [mul_assoc, ← Finset.mul_sum, h]

@[simp] theorem coeffEval_coeffOfRat {K : Type*} [Field K] [CharZero K] (t : K) (v : ℚ) :
    coeffEval t (coeffOfRat v) = (v : K) := by
  simp [coeffEval, coeffOfRat, apply_ite, ite_mul]

@[simp] theorem coeffEval_add {K : Type*} [Field K] [CharZero K] (t : K) (a b : Coeff8) :
    coeffEval t (a + b) = coeffEval t a + coeffEval t b := by
  simp [coeffEval, add_mul, Finset.sum_add_distrib]

@[simp] theorem coeffEval_scale {K : Type*} [Field K] [CharZero K] (t : K) (c : ℚ) (a : Coeff8) :
    coeffEval t (fun r ↦ c * a r) = (c : K) * coeffEval t a := by
  simp [coeffEval, Finset.mul_sum, mul_assoc]

/-- The two common eigenvalues of the sextic substitutions in the archived scaling. -/
def multiplierCoeffs : Fin 2 → Fin 8 → ℤ :=
  ![![32156250,-117906250,48234375,-69671875,64312500,-112546875,96468750,-37515625],
    ![1609386275207887453125,-2146274109184500000000,1671835811579373375000,
      -2091050869772983500000,1257645174580830375000,-2178910150085325375000,
      2206521769791083625000,-893653355798736750000]]

noncomputable def multiplier (a : Fin 2) : ℂ := CanonicalGenerators.eval z (multiplierCoeffs a)

/-- Both archived multipliers are nonzero, certified by reduction at the chosen prime over 127. -/
theorem multiplier_ne_zero (a : Fin 2) : multiplier a ≠ 0 := by
  have ha : ∀ a : Fin 2, CanonicalGenerators.eval (62 : ZMod 127) (multiplierCoeffs a) ≠ 0 := by
    decide +kernel
  let t := CanonicalGenerators.eval CanonicalField.z (multiplierCoeffs a)
  have hmap (S : Type) [CommRing S] (f : CanonicalField.R →+* S) :
      f t = CanonicalGenerators.eval (f CanonicalField.z) (multiplierCoeffs a) := by
    simp [t, CanonicalGenerators.eval, map_sum, map_mul, map_pow]
  intro h
  have ht : t = 0 := CanonicalField.toComplex_injective (by
    rw [hmap ℂ CanonicalField.toComplex, map_zero]
    exact h)
  have h' := congrArg CanonicalField.reduce ht
  rw [hmap (ZMod 127) CanonicalField.reduce, CanonicalField.reduce_z, map_zero] at h'
  exact ha a h'

end Paper60.Level63.QuotientPencil
