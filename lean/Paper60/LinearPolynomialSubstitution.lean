import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic

/-! Row-vector linear substitution in multivariate polynomials. -/

namespace Paper60.HomogeneousEvaluation

open MvPolynomial Matrix

noncomputable section

variable {K ι : Type*} [CommRing K] [Fintype ι]

/-- Substitution by the coordinates of the row vector (X A). -/
def linearSubstitution (A : Matrix ι ι K) :
    MvPolynomial ι K →ₐ[K] MvPolynomial ι K :=
  aeval ((X : ι → MvPolynomial ι K) ᵥ* A.map (algebraMap K (MvPolynomial ι K)))

/-- Evaluating after row-vector substitution gives evaluation at the transformed vector. -/
theorem aeval_comp_linearSubstitution {L : Type*} [CommRing L] [Algebra K L]
    (x : ι → L) (A : Matrix ι ι K) :
    (aeval x).comp (linearSubstitution A) = aeval (x ᵥ* A.map (algebraMap K L)) := by
  ext i
  simp only [AlgHom.comp_apply, linearSubstitution, aeval_X]
  rw [Matrix.vecMul, dotProduct, map_sum]
  simp [Matrix.vecMul, dotProduct, Matrix.map_apply]

theorem linearSubstitution_mul (A B : Matrix ι ι K) :
    (linearSubstitution A).comp (linearSubstitution B) = linearSubstitution (A * B) := by
  rw [linearSubstitution, aeval_comp_linearSubstitution, Matrix.vecMul_vecMul,
    ← Matrix.map_mul]
  rfl

theorem linearSubstitution_one [DecidableEq ι] :
    linearSubstitution (1 : Matrix ι ι K) = AlgHom.id K (MvPolynomial ι K) := by
  ext i : 1
  simp only [linearSubstitution, aeval_X, AlgHom.id_apply]
  have hm : (1 : Matrix ι ι K).map (algebraMap K (MvPolynomial ι K)) = 1 :=
    Matrix.map_one _ (map_zero _) (map_one _)
  rw [hm, Matrix.vecMul_one]

/-- Row-vector linear substitution is homogeneous of degree zero. -/
theorem linearSubstitution_isHomogeneous (A : Matrix ι ι K)
    {p : MvPolynomial ι K} {n : ℕ} (h : p.IsHomogeneous n) :
    (linearSubstitution A p).IsHomogeneous n := by
  rw [linearSubstitution, aeval_def]
  apply (one_mul n) ▸ h.eval₂ _ _ (fun r => isHomogeneous_C _ r) fun i => ?_
  unfold Matrix.vecMul dotProduct
  apply IsHomogeneous.sum
  intro j _
  change (X j * algebraMap K (MvPolynomial ι K) (A j i)).IsHomogeneous 1
  rw [MvPolynomial.algebraMap_eq]
  rw [mul_comm]
  exact isHomogeneous_C_mul_X _ _

end
end Paper60.HomogeneousEvaluation
