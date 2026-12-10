import Paper60.Level63DegreeCertificate
import Paper60.Level63CanonicalActions

/-! Evaluation of the explicit coordinate quotient at the released canonical vectors. -/

namespace Paper60.Level63

open MvPolynomial Matrix
open scoped Matrix MatrixGroups

noncomputable section

/-- The order change used in the characteristic-zero Hilbert-function bound. -/
def projectionCoordinatePerm : Equiv.Perm (Fin 9) where
  toFun := projectionCoordinates
  invFun := ![7, 0, 1, 2, 3, 4, 5, 6, 8]
  left_inv := by decide
  right_inv := by decide

/-- Evaluation in the projection order agrees with the original row-vector
quadratic form convention. -/
theorem eval_projectionQuadricOver_eq_quadricValue (q : Fin 21) (x : Fin 9 → ℂ) :
    MvPolynomial.eval (x ∘ projectionCoordinates) (projectionQuadricOver ℂ q) =
      CanonicalGenerators.quadricValue q x := by
  rw [eval_projectionQuadricOver]
  let e := projectionCoordinatePerm
  change (∑ i : Fin 9, ∑ j : Fin 9, (CanonicalGenerators.quadrics q (e i) (e j) : ℂ) *
    x (e i) * x (e j)) = _
  have inner (i : Fin 9) := Equiv.sum_comp e
    (fun j ↦ (CanonicalGenerators.quadrics q i j : ℂ) * x i * x j)
  simp_rw [inner]
  rw [Equiv.sum_comp e (fun i ↦
    ∑ j : Fin 9, (CanonicalGenerators.quadrics q i j : ℂ) * x i * x j)]
  simp only [CanonicalGenerators.quadricValue, Matrix.vecMul, dotProduct, Finset.sum_mul,
    CanonicalGenerators.quadric]
  rw [Finset.sum_comm]
  congr 1
  funext j
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (x i)]

/-- An original-order vector on the released cone kills the entire ideal after
the coordinate permutation used in the Hilbert-function bound. -/
theorem projectionIdeal_le_eval_ker (x : Fin 9 → ℂ) (hx : CanonicalGenerators.onCone x) :
    projectionIdealOver ℂ ≤ RingHom.ker (MvPolynomial.eval (x ∘ projectionCoordinates)) := by
  apply Ideal.span_le.mpr
  rintro _ ⟨q, rfl⟩
  apply RingHom.mem_ker.mpr
  rw [eval_projectionQuadricOver_eq_quadricValue]
  exact hx q

/-- Evaluation at any of the 96 transformed canonical vectors kills the entire
released ideal in projection coordinates. -/
theorem projectionIdeal_le_word_eval_ker (i : Fin 96) (x : Fin 9 → ℂ)
    (hx : CanonicalGenerators.onCone x) :
    projectionIdealOver ℂ ≤ RingHom.ker
      (MvPolynomial.eval ((x ᵥ* (CanonicalOrbit.wordUnit i : Matrix (Fin 9) (Fin 9) ℂ)) ∘
        projectionCoordinates)) :=
  projectionIdeal_le_eval_ker _ ((CanonicalOrbit.wordUnit_stabilizes i x).mpr hx)

end
end Paper60.Level63
