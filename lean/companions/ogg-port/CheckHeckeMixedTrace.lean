import CheckGaloisHecke

/-! # The mixed trace in the intersection calculation of Proposition 4.1

Write X = Tu, Y = vT and B for the transpose of T. On the invariant
strong subspace, X = Y. Expand the trace of (X+Y)ᵗ(X+Y) and subtract
its trace on that subspace. This exact formula isolates the single
positivity input needed on the complementary quotient. It does not
require choosing an invariant complement.
-/

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open scoped TensorProduct

noncomputable section

section Linear

variable {k W : Type*} [Field k] [AddCommGroup W] [Module k W]
local notation "tr" => LinearMap.trace k W

/-- Twice the symmetrized pairing on the two translates, in Tate normalization. -/
def mixedHeckeTrace (T B U U' V V' : Module.End k W) : k :=
  tr ((U' * B) * (V * T)) + tr ((B * V') * (T * U))

private theorem trace_conjugate_projector (S : Submodule k W)
    (E U U' A : Module.End k W) (hU : U * U' = 1)
    (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x)
    (hu : ∀ x ∈ S, U x ∈ S) (hu' : ∀ x ∈ S, U' x ∈ S)
    (ha : ∀ x ∈ S, A x ∈ S) :
    tr (U' * A * U * E) = tr (A * E) := by
  let Q := U * E * U'
  have hQ : Q * E = E := by
    refine LinearMap.ext fun x => ?_
    change U (E (U' (E x))) = E x
    rw [hfix _ (hu' _ (hE x))]
    exact LinearMap.congr_fun hU (E x)
  have he : E * (A * Q) = A * Q := by
    refine LinearMap.ext fun x => ?_
    exact hfix _ (ha _ (hu _ (hE (U' x))))
  calc
    _ = tr (U' * (A * (U * E))) := by simp only [mul_assoc]
    _ = tr (A * Q) := by rw [LinearMap.trace_mul_comm]; simp only [Q, mul_assoc]
    _ = tr (E * (A * Q)) := by rw [he]
    _ = tr (A * E) := by rw [LinearMap.trace_mul_comm, mul_assoc, hQ]

/-- The two mixed terms agree in trace with the norm term on the
strong part. The complementary part is left as one square. -/
theorem mixedHeckeTrace_identity (S : Submodule k W)
    (E T B U U' V V' : Module.End k W) (hU : U * U' = 1) (hV : V' * V = 1)
    (hE : ∀ x, E x ∈ S) (hfix : ∀ x ∈ S, E x = x)
    (hu : ∀ x ∈ S, U x ∈ S) (hu' : ∀ x ∈ S, U' x ∈ S)
    (ha : ∀ x ∈ S, (B * T) x ∈ S)
    (hagree : ∀ x ∈ S, T (U x) = V (T x)) :
    mixedHeckeTrace T B U U' V V' + 2 * tr (B * T) =
      4 * tr (B * T * E) +
        tr ((U' * B + B * V') * (T * U + V * T) * (1 - E)) := by
  have h₁ : tr (U' * B * (T * U)) = tr (B * T) := by
    rw [← mul_assoc, LinearMap.trace_mul_comm k _ U, ← mul_assoc, ← mul_assoc,
      hU, one_mul]
  have h₂ : B * V' * (V * T) = B * T := by rw [← mul_assoc, mul_assoc B V', hV, mul_one]
  have h₃ : tr (U' * B * (T * U) * E) = tr (B * T * E) := by
    rw [← mul_assoc, mul_assoc U' B T]
    exact trace_conjugate_projector S E U U' (B * T) hU hE hfix hu hu' ha
  have heq : T * U * E = V * T * E := LinearMap.ext fun x => hagree _ (hE x)
  have h₄ : tr (U' * B * (V * T) * E) = tr (B * T * E) := by
    rw [mul_assoc _ (V * T) E, ← heq, ← mul_assoc, h₃]
  have h₅ : B * V' * (T * U) * E = B * T * E := by
    rw [mul_assoc _ (T * U) E, heq, ← mul_assoc, h₂]
  rw [mul_sub, mul_one, map_sub, add_mul, mul_add, mul_add, h₂, add_mul, add_mul, add_mul, h₅]
  simp only [mixedHeckeTrace, map_add, h₁, h₃, h₄]
  ring

theorem mixedHeckeTrace_of_eq (T B U U' V V' : Module.End k W)
    (hU : U * U' = 1) (hV : V' * V = 1) (h : T * U = V * T) :
    mixedHeckeTrace T B U U' V V' = 2 * tr (B * T) := by
  unfold mixedHeckeTrace
  rw [h, ← mul_assoc (B * V'), mul_assoc B V', hV, mul_one, ← h, ← mul_assoc,
    LinearMap.trace_mul_comm k _ U, ← mul_assoc, ← mul_assoc, hU, one_mul, two_mul]

end Linear

#print axioms mixedHeckeTrace_identity
#print axioms mixedHeckeTrace_of_eq

end
end Paper60.OggPort
