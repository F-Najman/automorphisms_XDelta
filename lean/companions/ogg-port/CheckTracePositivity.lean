import CheckHeckeMixedTrace

/-! # The trace estimate for the complementary quotient

The required positivity is a sum of squares in any compatible Hermitian
realization. We keep the compatibility of the geometric transpose and
the polarization as an explicit input. No bound on a mixed trace is assumed.
-/

set_option autoImplicit false

namespace Paper60.OggPort

open scoped Matrix ComplexOrder

noncomputable section

variable {k W J : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Fintype J] [DecidableEq J]
local notation "tr" => LinearMap.trace k W

omit [DecidableEq J] in
private theorem trace_square_projector_nonneg (A P : Matrix J J ℂ)
    (hid : P * P = P) (hself : Pᴴ = P) :
    0 ≤ (Matrix.trace (Aᴴ * A * P)).re := by
  have he : Matrix.trace ((A * P)ᴴ * (A * P)) = Matrix.trace (Aᴴ * A * P) := by
    rw [Matrix.conjTranspose_mul, hself, mul_assoc, Matrix.trace_mul_comm,
      ← mul_assoc, mul_assoc _ P, hid]
  rw [← he]
  exact (Complex.nonneg_iff.mp (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg).1

/-- Write the mixed term as the sum of the two cross traces. Its real part
is at least twice the difference between the two diagonal contributions. -/
theorem mixedHeckeTrace_bound (τ : k →+* ℂ) (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ F, (ρ F).trace = τ (tr F))
    (E T B U U' V V' : Module.End k W)
    (hid : E * E = E) (hE : (ρ E)ᴴ = ρ E)
    (hT : (ρ T)ᴴ = ρ B) (hU : (ρ U)ᴴ = ρ U') (hV : (ρ V)ᴴ = ρ V')
    (he : mixedHeckeTrace T B U U' V V' + 2 * tr (B * T) =
      4 * tr (B * T * E) + tr ((U' * B + B * V') * (T * U + V * T) * (1 - E))) :
    2 * (2 * (τ (tr (B * T * E))).re - (τ (tr (B * T))).re) ≤
      (τ (mixedHeckeTrace T B U U' V V')).re := by
  let A := T * U + V * T
  have hA : (ρ A)ᴴ = ρ (U' * B + B * V') := by
    simp only [A, map_add, map_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hT, hU, hV]
  have hP : (1 - ρ E) * (1 - ρ E) = 1 - ρ E := by
    rw [sub_mul, one_mul, mul_sub, mul_one, ← map_mul, hid, sub_self, sub_zero]
  have hsa : (1 - ρ E)ᴴ = 1 - ρ E := by simp only [Matrix.conjTranspose_sub,
    Matrix.conjTranspose_one, hE]
  have hn := trace_square_projector_nonneg (ρ A) _ hP hsa
  rw [hA, ← map_one ρ, ← map_sub, ← map_mul, ← map_mul, htr] at hn
  have he' := congrArg (fun z => (τ z).re) he
  simp only [map_add, map_mul, map_ofNat, Complex.add_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at he'
  unfold A at hn
  linarith

#print axioms mixedHeckeTrace_bound

end
end Paper60.OggPort
