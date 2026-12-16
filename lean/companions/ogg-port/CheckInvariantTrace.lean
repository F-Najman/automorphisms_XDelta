import CheckHeckeMixedTrace

/-! # Positivity of the trace on an invariant quotient

For the trace estimate in Proposition 4.1(b), the projector onto the strong
subspace can be arbitrary. In a Hermitian realization replace it by the
orthogonal projector onto the same image. Invariance makes the two projected
traces equal, even if the original kernel is not invariant.
-/

set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Paper60.OggPort

open scoped Matrix ComplexOrder

noncomputable section

variable {k W J : Type*} [Field k] [AddCommGroup W] [Module k W]
  [Fintype J] [DecidableEq J]
local notation "tr" => LinearMap.trace k W

private theorem orthogonal_matrix_of_idempotent (P : Matrix J J ℂ) (hp : P * P = P) :
    ∃ Q : Matrix J J ℂ, Qᴴ = Q ∧ Q * P = P ∧ P * Q = Q := by
  have hm (A B : Matrix J J ℂ) :
      (A * B).toEuclideanLin = A.toEuclideanLin.comp B.toEuclideanLin := by
    rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
    exact Matrix.toLin_mul _ (EuclideanSpace.basisFun J ℂ).toBasis _ _ _
  let S := LinearMap.range P.toEuclideanLin
  let Q : Matrix J J ℂ := Matrix.toEuclideanLin.symm S.starProjection.toLinearMap
  have hQ : Q.toEuclideanLin = S.starProjection.toLinearMap :=
    Matrix.toEuclideanLin.apply_symm_apply _
  refine ⟨Q, ?_, ?_, ?_⟩
  · apply Matrix.toEuclideanLin.injective
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hQ, ContinuousLinearMap.adjoint_toLinearMap]
    exact congrArg ContinuousLinearMap.toLinearMap (isSelfAdjoint_starProjection S)
  · apply Matrix.toEuclideanLin.injective
    rw [hm, hQ]
    exact LinearMap.ext fun x => Submodule.starProjection_eq_self_iff.mpr ⟨x, rfl⟩
  · apply Matrix.toEuclideanLin.injective
    rw [hm, hQ]
    refine LinearMap.ext fun x => ?_
    change P.toEuclideanLin (S.starProjection x) = S.starProjection x
    obtain ⟨y, hy⟩ := S.starProjection_apply_mem x
    rw [← hy, ← LinearMap.comp_apply, ← hm, hp]

/-- Positivity of the trace of the operator induced by AᴴA on the quotient
by the image of P. Only this image must be invariant. -/
theorem trace_square_quotient_nonneg (A P : Matrix J J ℂ)
    (hid : P * P = P) (hinv : (1 - P) * (Aᴴ * A) * P = 0) :
    0 ≤ Matrix.trace (Aᴴ * A * (1 - P)) := by
  obtain ⟨Q, hself, hQP, hPQ⟩ := orthogonal_matrix_of_idempotent P hid
  have hQQ : Q * Q = Q := by
    calc
      _ = Q * (P * Q) := by rw [hPQ]
      _ = Q := by rw [← mul_assoc, hQP, hPQ]
  rw [mul_assoc, sub_mul, one_mul, sub_eq_zero] at hinv
  have hf : Q * (Aᴴ * A * P) = Aᴴ * A * P := by
    calc
      _ = Q * (P * (Aᴴ * A * P)) := by rw [← hinv]
      _ = _ := by rw [← mul_assoc, hQP, ← hinv]
  have ht : Matrix.trace (Aᴴ * A * P) = Matrix.trace (Aᴴ * A * Q) := by
    rw [← hf, Matrix.trace_mul_comm, mul_assoc (Aᴴ * A), hPQ]
  have hc : (1 - Q) * (1 - Q) = 1 - Q := by
    rw [sub_mul, one_mul, mul_sub, mul_one, hQQ, sub_self, sub_zero]
  have he : Matrix.trace ((A * (1 - Q))ᴴ * (A * (1 - Q))) =
      Matrix.trace (Aᴴ * A * (1 - P)) := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hself,
      mul_assoc, Matrix.trace_mul_comm, ← mul_assoc, mul_assoc _ (1 - Q), hc,
      mul_sub, mul_sub, Matrix.trace_sub, Matrix.trace_sub, ht]
  rw [← he]
  exact (Matrix.posSemidef_conjTranspose_mul_self _).trace_nonneg

/-- The trace against an arbitrary projection onto an invariant subspace
equals the trace of the restriction. -/
theorem trace_mul_projector_eq_trace_restrict [Module.Finite k W]
    (S : Submodule k W) (A E : Module.End k W)
    (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x) (hA : ∀ x ∈ S, A x ∈ S) :
    tr (A * E) = LinearMap.trace k S (A.restrict hA) := by
  let r := E.codRestrict S hE
  have h : r.comp (A.comp S.subtype) = A.restrict hA :=
    LinearMap.ext fun x => Subtype.ext (hfix _ (hA _ x.property))
  change tr ((A.comp S.subtype).comp r) = _
  rw [LinearMap.trace_comp_comm', h]

/-- The mixed trace estimate when the strong subspace is invariant under
the square of the sum of the two translates. -/
theorem mixedHeckeTrace_bound_of_invariant (τ : k →+* ℂ) (ρ : Module.End k W →+* Matrix J J ℂ)
    (htr : ∀ F, (ρ F).trace = τ (tr F))
    (E T B U U' V V' : Module.End k W)
    (hid : E * E = E)
    (hinv : (1 - E) * ((U' * B + B * V') * (T * U + V * T)) * E = 0)
    (hT : (ρ T)ᴴ = ρ B) (hU : (ρ U)ᴴ = ρ U') (hV : (ρ V)ᴴ = ρ V')
    (he : mixedHeckeTrace T B U U' V V' + 2 * tr (B * T) =
      4 * tr (B * T * E) + tr ((U' * B + B * V') * (T * U + V * T) * (1 - E))) :
    2 * (2 * (τ (tr (B * T * E))).re - (τ (tr (B * T))).re) ≤
      (τ (mixedHeckeTrace T B U U' V V')).re := by
  let A := T * U + V * T
  have hA : (ρ A)ᴴ = ρ (U' * B + B * V') := by
    simp only [A, map_add, map_mul, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      hT, hU, hV]
  have hp : ρ E * ρ E = ρ E := by rw [← map_mul, hid]
  have hs : (1 - ρ E) * ((ρ A)ᴴ * ρ A) * ρ E = 0 := by
    rw [hA, ← map_one ρ, ← map_sub, ← map_mul, ← map_mul, ← map_mul, hinv, map_zero]
  have hn := (Complex.nonneg_iff.mp (trace_square_quotient_nonneg (ρ A) _ hp hs)).1
  rw [hA, ← map_one ρ, ← map_sub, ← map_mul, ← map_mul, htr] at hn
  have he' := congrArg (fun z => (τ z).re) he
  simp only [map_add, map_mul, map_ofNat, Complex.add_re, Complex.mul_re,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero] at he'
  unfold A at hn
  linarith

#print axioms trace_square_quotient_nonneg
#print axioms trace_mul_projector_eq_trace_restrict
#print axioms mixedHeckeTrace_bound_of_invariant

end
end Paper60.OggPort
