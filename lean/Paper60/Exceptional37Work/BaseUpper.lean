import Paper60.Exceptional37Work.SexticStabilizer
import TauCeti.FieldTheory.FunctionField.Hyperelliptic.Automorphism
import TauCeti.FieldTheory.RatFunc.Mobius
import TauCeti.FieldTheory.RatFunc.Automorphism

/-! # Upper bound from the Mazur–Swinnerton-Dyer model

Let `F / ℂ` be a function field of genus at least two, `x ∈ F` transcendental with
`[F : ℂ(x)] = 2`, and `y ∈ F` with `y² = -x⁶ - 9x⁴ - 11x² + 37`.  Then every automorphism of
`F / ℂ` sends `x` to `±x`, and `F` has at most four automorphisms.

Every automorphism `σ` preserves `ℂ(x)` (Tau Ceti), so `σ x = (ax + b)/(cx + d)`.  Writing
`σ y · (cx + d)³ = p + q y` with `p, q ∈ ℂ(x)`, squaring shows `p = 0` and
`F(ax + b, cx + d) = q² f(x)`; since `f` is squarefree of degree six, `q` is constant, and the
stabilizer theorem `Stab.stabilizer` gives `b = c = 0`, `a = ±d`. -/

namespace Paper60.Base37.Upper

open Polynomial IntermediateField TauCeti
open scoped IntermediateField

noncomputable section

/-- The sextic as a polynomial. -/
def sexticPoly : ℂ[X] := -X ^ 6 - C 9 * X ^ 4 - C 11 * X ^ 2 + C 37

/-- The binary sextic `F(aX + b, cX + d)` as a polynomial. -/
def Gpoly (a b c d : ℂ) : ℂ[X] :=
  -(C a * X + C b) ^ 6 - C 9 * (C a * X + C b) ^ 4 * (C c * X + C d) ^ 2 -
    C 11 * (C a * X + C b) ^ 2 * (C c * X + C d) ^ 4 + C 37 * (C c * X + C d) ^ 6

theorem eval_sexticPoly (w : ℂ) : sexticPoly.eval w = Stab.sextic w := by
  simp [sexticPoly, Stab.sextic]

theorem eval_Gpoly (a b c d w : ℂ) : (Gpoly a b c d).eval w = Stab.Fh (a * w + b) (c * w + d) := by
  simp [Gpoly, Stab.Fh]

theorem natDegree_sexticPoly : sexticPoly.natDegree = 6 := by
  unfold sexticPoly; compute_degree!

theorem natDegree_Gpoly_le (a b c d : ℂ) : (Gpoly a b c d).natDegree ≤ 6 := by
  unfold Gpoly; compute_degree

theorem sexticPoly_ne_zero : sexticPoly ≠ 0 := by
  intro h
  have := natDegree_sexticPoly
  rw [h, natDegree_zero] at this
  norm_num at this

theorem squarefree_sexticPoly : Squarefree sexticPoly := by
  apply Polynomial.Separable.squarefree
  refine ⟨C (1 / 37) * (1 - C (3 / 16) * X ^ 4),
    C (1 / 37) * (-C (1 / 2) * X + C (3 / 32) * X ^ 3 + C (1 / 32) * X ^ 5), ?_⟩
  simp only [sexticPoly, derivative_add, derivative_sub, derivative_neg, derivative_X_pow,
    derivative_C, derivative_mul]
  apply Polynomial.funext
  intro w
  simp only [eval_add, eval_mul, eval_sub, eval_neg, eval_C, eval_X, eval_pow, eval_one,
    eval_zero]
  push_cast
  ring

/-- **`G D² = N² f` with `N, D` coprime forces `G = λ f`.** -/
theorem eq_smul_of_mul_sq {G N D : ℂ[X]} (hG : G ≠ 0) (hGdeg : G.natDegree ≤ 6)
    (hcop : IsCoprime N D) (h : G * D ^ 2 = N ^ 2 * sexticPoly) :
    ∃ lam : ℂ, G = C lam * sexticPoly := by
  have hD : D ^ 2 ∣ sexticPoly := by
    have h1 : D ^ 2 ∣ N ^ 2 * sexticPoly := ⟨G, by rw [← h]; ring⟩
    exact (IsCoprime.pow hcop).symm.dvd_of_dvd_mul_left h1
  have hDu : IsUnit D := squarefree_sexticPoly D (by rw [← sq]; exact hD)
  obtain ⟨d0, hd0, hDd⟩ := Polynomial.isUnit_iff.mp hDu
  have hd0' : d0 ≠ 0 := hd0.ne_zero
  have hN : N ≠ 0 := by
    rintro rfl
    rw [← hDd] at h
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_mul,
      mul_eq_zero, pow_eq_zero_iff, C_eq_zero] at h
    tauto
  have hdeg : (N ^ 2 * sexticPoly).natDegree ≤ 6 := by
    rw [← h, ← hDd, ← C_pow, natDegree_mul_C (pow_ne_zero _ hd0')]
    exact hGdeg
  rw [natDegree_mul (pow_ne_zero _ hN) sexticPoly_ne_zero, natDegree_pow,
    natDegree_sexticPoly] at hdeg
  have hN0 : N.natDegree = 0 := by omega
  rw [Polynomial.natDegree_eq_zero] at hN0
  obtain ⟨n0, rfl⟩ := hN0
  refine ⟨n0 ^ 2 / d0 ^ 2, ?_⟩
  rw [← hDd] at h
  have hc : C (d0 ^ 2) ≠ 0 := C_ne_zero.mpr (pow_ne_zero _ hd0')
  apply mul_right_cancel₀ hc
  rw [← C_pow, ← C_pow] at h
  calc G * C (d0 ^ 2) = C (n0 ^ 2) * sexticPoly := h
    _ = C (n0 ^ 2 / d0 ^ 2) * sexticPoly * C (d0 ^ 2) := by
      rw [mul_comm _ (C (d0 ^ 2)), ← mul_assoc, ← C_mul, mul_div_cancel₀ _ (pow_ne_zero _ hd0')]

end

end Paper60.Base37.Upper
