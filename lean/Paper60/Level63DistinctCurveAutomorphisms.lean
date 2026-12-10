import Paper60.ProjectiveCoordinateField
import Paper60.Level63WordRelations
import Paper60.Level63LiftDescent
import TauCeti.FieldTheory.FunctionField.ConstantField
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Distinct actions on the meromorphic function field

A scalar over the function field fixing a generic projective coordinate vector is
already a constant, by the characteristic polynomial. Linear independence of the
coordinates then detects scalar matrices.
-/

namespace Paper60

open Matrix TauCeti
open scoped Matrix MatrixGroups

noncomputable section

variable {ι K L : Type*} [Field K] [IsAlgClosed K] [Field L] [Algebra K L]
  [Fintype ι] [DecidableEq ι]

omit [IsAlgClosed K] [DecidableEq ι] in
private theorem matrixRow_mul (x : ι → L) (A B : Matrix ι ι K) :
    projectiveMatrixRow x (A * B) = projectiveMatrixRow (projectiveMatrixRow x A) B := by
  simp [projectiveMatrixRow, Matrix.map_mul, Matrix.vecMul_vecMul]

omit [IsAlgClosed K] in
private theorem matrixRow_one (x : ι → L) :
    projectiveMatrixRow x (1 : Matrix ι ι K) = x := by
  simp [projectiveMatrixRow, Matrix.map_one]

omit [IsAlgClosed K] [DecidableEq ι] in
private theorem matrixRow_smul (x : ι → L) (A : Matrix ι ι K) (c : L) :
    projectiveMatrixRow (c • x) A = c • projectiveMatrixRow x A := by
  simp [projectiveMatrixRow, Matrix.smul_vecMul]

private theorem leftEigenscalar_mem_range (x : ι → L) (hx : x ≠ 0) (A : Matrix ι ι K) (scalar : L)
    (h : projectiveMatrixRow x A = scalar • x) : ∃ c : K, algebraMap K L c = scalar := by
  have hs : x ᵥ* (Matrix.scalar ι scalar : Matrix ι ι L) = scalar • x := by
    change x ᵥ* Matrix.diagonal (fun _ : ι ↦ scalar) = _
    ext i
    rw [Matrix.vecMul_diagonal, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hzero : x ᵥ* (Matrix.scalar ι scalar - A.map (algebraMap K L)) = 0 := by
    rw [Matrix.vecMul_sub, hs]
    exact sub_eq_zero.mpr h.symm
  have hd := (Matrix.exists_vecMul_eq_zero_iff).mp ⟨x, hx, hzero⟩
  have hint : IsIntegral K scalar := by
    refine ⟨A.charpoly, A.charpoly_monic, ?_⟩
    rwa [Polynomial.eval₂_eq_eval_map, ← Matrix.charpoly_map, Matrix.eval_charpoly]
  have hc : IsIntegrallyClosedIn K L := TauCeti.isIntegrallyClosedIn_of_isAlgClosed
  exact hc.isIntegral_iff.mp hint

/-- A coefficient-field matrix fixing the generic projective point of a linearly
independent tuple is a scalar matrix. -/
theorem matrix_eq_scalar_of_projective_fixed (x : ι → L) (hx : LinearIndependent K x)
    (hx0 : x ≠ 0) (A : Matrix ι ι K) (scalar : L)
    (h : projectiveMatrixRow x A = scalar • x) :
    ∃ c : K, algebraMap K L c = scalar ∧ A = Matrix.scalar ι c := by
  obtain ⟨c, hc⟩ := leftEigenscalar_mem_range x hx0 A scalar h
  refine ⟨c, hc, Matrix.ext fun i j ↦ ?_⟩
  have hscalar : projectiveMatrixRow x (Matrix.scalar ι c) = scalar • x := by
    change x ᵥ* (Matrix.diagonal (fun _ : ι ↦ c)).map (algebraMap K L) = _
    rw [Matrix.diagonal_map (map_zero (algebraMap K L))]
    ext i
    simp [Matrix.vecMul_diagonal, hc, mul_comm]
  have hRow := congrFun (h.trans hscalar.symm) j
  have he : Fintype.linearCombination K x (fun i ↦ A i j) =
      Fintype.linearCombination K x (fun i ↦ (Matrix.scalar ι c) i j) := by
    simpa [Fintype.linearCombination_apply, Algebra.smul_def, projectiveMatrixRow,
      Matrix.vecMul, dotProduct, Matrix.map_apply, mul_comm] using hRow
  exact congrFun (hx.fintypeLinearCombination_injective he) i

/-- Normalized evaluations of a linearly independent tuple distinguish different
projective matrices. -/
theorem projectiveMatrix_mk_eq_of_ratios_eq (x : ι → L) (hx : LinearIndependent K x)
    (A B : GL ι K) (s : ι)
    (hA : projectiveMatrixRow x (A : Matrix ι ι K) s ≠ 0)
    (hB : projectiveMatrixRow x (B : Matrix ι ι K) s ≠ 0)
    (he : projectiveRatios (projectiveMatrixRow x (A : Matrix ι ι K)) s =
      projectiveRatios (projectiveMatrixRow x (B : Matrix ι ι K)) s) :
    ProjGenLinGroup.mk A = ProjGenLinGroup.mk B := by
  let a := projectiveMatrixRow x (A : Matrix ι ι K)
  let b := projectiveMatrixRow x (B : Matrix ι ι K)
  let c := b s / a s
  have hscale : b = c • a := by
    funext j
    have hh := congrFun he j
    change a j / a s = b j / b s at hh
    change b j = b s / a s * a j
    rw [div_mul_eq_mul_div]
    exact (eq_div_iff hA).mpr (by
      simpa only [mul_comm (b s) (a j)] using ((div_eq_div_iff hA hB).mp hh).symm)
  have hAinv : projectiveMatrixRow a (↑A⁻¹ : Matrix ι ι K) = x := by
    have hm : (A : Matrix ι ι K) * (↑A⁻¹ : Matrix ι ι K) = 1 := A.val_inv
    rw [show a = projectiveMatrixRow x (A : Matrix ι ι K) by rfl, ← matrixRow_mul, hm,
      matrixRow_one]
  have hfix : projectiveMatrixRow x ((B : Matrix ι ι K) * (↑A⁻¹ : Matrix ι ι K)) = c • x := by
    rw [matrixRow_mul]
    change projectiveMatrixRow b (↑A⁻¹ : Matrix ι ι K) = _
    rw [hscale, matrixRow_smul, hAinv]
  have hx0 : x ≠ 0 := fun h ↦ hx.ne_zero s (by simp [h])
  obtain ⟨d, hd, hscalar⟩ := matrix_eq_scalar_of_projective_fixed x hx hx0 _ _ hfix
  have hd0 : d ≠ 0 := by
    intro h0
    have hc0 : c = 0 := by simpa [h0] using hd.symm
    exact div_ne_zero hB hA hc0
  let u := Units.mk0 d hd0
  have hGL : B * A⁻¹ = GeneralLinearGroup.scalar ι u := by
    apply Units.ext
    simpa only [Units.val_mul, GeneralLinearGroup.coe_scalar, u, Units.val_mk0] using hscalar
  have hB' : B = GeneralLinearGroup.scalar ι u * A := by
    rw [← hGL, mul_assoc, inv_mul_cancel, mul_one]
  rw [hB', map_mul, ProjGenLinGroup.mk_scalar, one_mul]

end

namespace Level63

open MvPolynomial TauCeti.RiemannSurface HomogeneousEvaluation CanonicalOrbit

noncomputable section

private instance : CompactSpace CoverCurve :=
  (gammaDelta 63 delta63).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The projective matrix words induce distinct biholomorphisms of the actual
compact curve when its meromorphic coordinates generate the field and obey
the verified rank growth and cone equations. -/
theorem exists_distinctCurveAutomorphisms_of_coordinates (x : Fin 9 → CoverField) (s : Fin 9)
    (hlin : LinearIndependent ℂ x) (hgen : projectiveCoordinateField ℂ x s = ⊤)
    (hcone : onConeOver x) (c : ℕ)
    (hgrowth : ∀ n, 9 * n ≤ imageRank (aeval (R := ℂ) (x ∘ projectionCoordinates)) n + c) :
    ∃ e : Fin 96 ↪ CoverAut, ∀ i (p : MvPolynomial (Fin 9) ℂ),
      MeromorphicComparison.comapEquiv (e i) (aeval (projectiveRatios x s) p) =
        aeval (projectiveRatios (wordVector i x) s) p := by
  classical
  have hs : x s ≠ 0 := hlin.ne_zero s
  have rel (i : Fin 96) (p : MvPolynomial (Fin 9) ℂ) (n : ℕ) (hp : p.IsHomogeneous n) :
      aeval x p = 0 ↔ aeval (wordVector i x) p = 0 :=
    word_preserves_homogeneous_relations_original x hcone c hgrowth i p n hp
  have result (i : Fin 96) : ∃ e : CoverField ≃ₐ[ℂ] CoverField, ∀ p : MvPolynomial (Fin 9) ℂ,
      e (aeval (projectiveRatios x s) p) = aeval (projectiveRatios (wordVector i x) s) p :=
    exists_projectiveMatrixAutomorphism_of_homogeneous_relations x (wordUnit i) hs hgen (rel i)
  choose e he using result
  have hp (i : Fin 96) : wordVector i x s ≠ 0 := by
    intro h
    apply hs
    have eh := (rel i (X s) 1 (isHomogeneous_X ℂ s)).mpr (by simpa using h)
    simpa using eh
  have hinj : Function.Injective e := by
    intro i j hij
    apply projectiveWords_injective
    apply projectiveMatrix_mk_eq_of_ratios_eq x hlin (wordUnit i) (wordUnit j) s (hp i) (hp j)
    funext k
    change projectiveRatios (wordVector i x) s k = projectiveRatios (wordVector j x) s k
    simpa only [aeval_X] using ((he i (X k)).symm.trans
      ((congrArg (fun f : CoverField ≃ₐ[ℂ] CoverField ↦ f (aeval (projectiveRatios x s) (X k))) hij).trans
        (he j (X k))))
  refine ⟨⟨fun i ↦ MeromorphicComparison.comapEquiv.symm (e i),
    MeromorphicComparison.comapEquiv.symm.injective.comp hinj⟩, fun i p ↦ ?_⟩
  change MeromorphicComparison.comapEquiv
    (MeromorphicComparison.comapEquiv.symm (e i)) (aeval (projectiveRatios x s) p) = _
  rw [Equiv.apply_symm_apply]
  exact he i p

end
end Level63
end Paper60
