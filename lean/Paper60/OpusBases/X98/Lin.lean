import Mathlib

/-! # Sparse linear elimination certificates

A family of linear equations `Σ_v M e v · u v = 0` (integer coefficients, unknowns `u v ∈ ℂ`)
implies `Σ_v tg v · u v = 0` as soon as `d · tg` is the combination `Σ_{(e, c) ∈ lam} c · M e` for
some `d ≠ 0` (`lin_cert`). The combination is a sparse list and the identity is checked
coefficientwise by the kernel. -/

namespace Paper60.OpusBases.X98

open Finset

/-- `Σ_{(e, c) ∈ l} c · f e`. -/
def sdot {κ : Type*} (l : List (κ × ℤ)) (f : κ → ℤ) : ℤ := (l.map fun p => p.2 * f p.1).sum

theorem sdot_nil {κ : Type*} (f : κ → ℤ) : sdot [] f = 0 := rfl

theorem sdot_cons {κ : Type*} (p : κ × ℤ) (l : List (κ × ℤ)) (f : κ → ℤ) :
    sdot (p :: l) f = p.2 * f p.1 + sdot l f := by
  simp [sdot]

theorem sum_sdot {ι κ : Type*} [Fintype ι] (M : κ → ι → ℤ) (u : ι → ℂ) (l : List (κ × ℤ))
    (hu : ∀ e, ∑ v, (M e v : ℂ) * u v = 0) :
    ∑ v, (sdot l (fun e => M e v) : ℂ) * u v = 0 := by
  induction l with
  | nil => simp [sdot_nil]
  | cons p l ih =>
    simp only [sdot_cons, Int.cast_add, Int.cast_mul, add_mul, sum_add_distrib, ih, add_zero]
    simp only [mul_assoc, ← mul_sum, hu, mul_zero]

/-- **Linear elimination.** -/
theorem lin_cert {ι κ : Type*} [Fintype ι] (M : κ → ι → ℤ) (lam : List (κ × ℤ)) (d : ℤ)
    (tg : ι → ℤ) (hd : d ≠ 0) (hc : ∀ v, sdot lam (fun e => M e v) = d * tg v) (u : ι → ℂ)
    (hu : ∀ e, ∑ v, (M e v : ℂ) * u v = 0) : ∑ v, (tg v : ℂ) * u v = 0 := by
  have h := sum_sdot M u lam hu
  simp only [hc, Int.cast_mul, mul_assoc, ← mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by exact_mod_cast hd)

/-- **Linear elimination**, target already scaled. -/
theorem lin_cert' {ι κ : Type*} [Fintype ι] (M : κ → ι → ℤ) (lam : List (κ × ℤ))
    (tg : ι → ℤ) (hc : ∀ v, sdot lam (fun e => M e v) = tg v) (u : ι → ℂ)
    (hu : ∀ e, ∑ v, (M e v : ℂ) * u v = 0) : ∑ v, (tg v : ℂ) * u v = 0 := by
  have h := sum_sdot M u lam hu
  simpa only [hc] using h

end Paper60.OpusBases.X98
