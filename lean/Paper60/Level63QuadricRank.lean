import Paper60.Level63QuadricRankData

namespace Paper60.Level63.QuadricRank
open CanonicalQExpansion CanonicalGenerators UpperHalfPlane
open scoped BigOperators ModularForm UpperHalfPlane Matrix

/-- A quadratic coefficient vector with vanishing Fourier samples has an explicit
expansion in the 21 archived equations. -/
theorem decompose (c : Fin 45 → ℂ) (hc : ∀ t, ∑ a, c a * fourier a t = 0) (m : Fin 45) :
    ∑ q, c (pivot q) * (equation q m : ℂ) = 6 * c m := by
  have hi (a : Fin 45) : (∑ q : Fin 21, if a = pivot q then (equation q m : ℂ) else 0) +
      ∑ t, (fourier a t : ℂ) * interpolate t m = if a = m then (6:ℂ) else 0 := by
    have h := congrArg (Int.cast : ℤ → ℂ) (interpolation a m)
    simpa only [Int.cast_sum, Int.cast_add, Int.cast_mul, apply_ite (Int.cast : ℤ → ℂ), Int.cast_zero, Int.cast_ofNat] using h
  have H := Finset.sum_congr (s₁ := Finset.univ) rfl (fun a _ => congrArg (c a * ·) (hi a))
  simp only [mul_add, Finset.mul_sum, Finset.sum_add_distrib] at H
  conv at H => lhs; lhs; rw [Finset.sum_comm]
  conv at H => lhs; rhs; rw [Finset.sum_comm]
  simp only [← mul_assoc, ← Finset.sum_mul, hc, zero_mul, Finset.sum_const_zero, add_zero] at H
  simpa [mul_ite, mul_comm] using H

end Paper60.Level63.QuadricRank
