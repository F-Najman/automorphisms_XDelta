import Paper60.Exceptional108Work.HilbertBound
import Paper60.ProjectiveCoordinateField

/-!
# Harrison's involution as a graded substitution preserving the quadric ideal

`sigmaSubst z c` is the linear substitution `Xᵢ ↦ coef i · X (perm i)` of
`MvPolynomial (Fin 10) ℂ`, with `z² = -3`, `c³ = 2`.  It is an involution, preserves degrees,
maps the ideal of the 28 quadrics into itself (`quadric_comp`, transported through
`MvPolynomial.funext`), and evaluating after it is evaluating at `x ᵥ* sigmaMatrix`.
-/

namespace Paper60.Exceptional108

open MvPolynomial
open scoped Matrix

noncomputable section

/-- `σ(x)ᵢ = sigmaCoef i * x (sigmaPerm i)`. -/
def sigmaPerm : Fin 10 → Fin 10 := ![0, 2, 1, 3, 6, 7, 4, 5, 9, 8]

def sigmaCoef (z c : ℂ) : Fin 10 → ℂ :=
  ![1, z, -z / 3, 1, c * (-z / 3), c ^ 2 * (-z / 3), z * (c ^ 2 / 2), z * (c / 2), -c, -(c ^ 2 / 2)]

theorem sigma_apply (z c : ℂ) (x : Fin 10 → ℂ) (i : Fin 10) :
    sigma z c x i = sigmaCoef z c i * x (sigmaPerm i) := by
  fin_cases i <;> simp [sigma, sigmaCoef, sigmaPerm]

private theorem aeval_eq_eval' (x : Fin 10 → ℂ) (p : MvPolynomial (Fin 10) ℂ) :
    aeval x p = eval x p := rfl

/-- The substitution on polynomials. -/
def sigmaSubst (z c : ℂ) : MvPolynomial (Fin 10) ℂ →ₐ[ℂ] MvPolynomial (Fin 10) ℂ :=
  aeval fun i ↦ C (sigmaCoef z c i) * X (sigmaPerm i)

theorem sigmaSubst_X (z c : ℂ) (i : Fin 10) :
    sigmaSubst z c (X i) = C (sigmaCoef z c i) * X (sigmaPerm i) := by
  simp [sigmaSubst]

theorem eval_sigmaSubst (z c : ℂ) (x : Fin 10 → ℂ) (p : MvPolynomial (Fin 10) ℂ) :
    eval x (sigmaSubst z c p) = eval (sigma z c x) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sigmaSubst]
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, sigmaSubst_X]
    simp [sigma_apply]

theorem sigmaSubst_isHomogeneous (z c : ℂ) {n : ℕ} {p : MvPolynomial (Fin 10) ℂ}
    (hp : p.IsHomogeneous n) : (sigmaSubst z c p).IsHomogeneous n := by
  have h := hp.eval₂ (algebraMap ℂ (MvPolynomial (Fin 10) ℂ))
    (fun i ↦ C (sigmaCoef z c i) * X (sigmaPerm i))
    (fun r ↦ isHomogeneous_C _ r)
    (fun i ↦ by simpa using (isHomogeneous_C _ (sigmaCoef z c i)).mul (isHomogeneous_X ℂ (sigmaPerm i)))
  simpa [sigmaSubst, aeval_def] using h

/-- Harrison's combination of quadrics, over any `ℂ`-module. -/
def imgGen {M : Type*} [AddCommGroup M] [Module ℂ M] (z c : ℂ) (Q : Fin 28 → M) : Fin 28 → M :=
  let w := -z / 3
  ![w • Q 10, -w • Q 18, -(c ^ 2 / 2) • Q 8, (c * w / 2) • (Q 19 + Q 6),
    (c * w / 2) • (Q 6 - Q 19), -(c ^ 2 * w / 2) • Q 16, (z * c ^ 2 / 2) • (Q 3 + Q 4),
    (c ^ 2 / 2) • Q 9, -c • Q 2, c • Q 7, z • Q 0, -(c ^ 2 * w / 2) • (Q 16 + (2 : ℂ) • Q 26),
    Q 12, Q 13, (c / 2) • (Q 20 - Q 27), (1 / 3 : ℂ) • (Q 22 + Q 24), -(z * c) • Q 5,
    (c / 2) • (Q 25 + Q 27), -z • Q 1, (z * c ^ 2 / 2) • (Q 3 - Q 4),
    (c ^ 2 / 2) • (Q 21 + Q 14), (c / 2) • (Q 20 + Q 27), Q 22, Q 23, (3 : ℂ) • Q 15 - Q 22,
    (c ^ 2 / 2) • ((2 : ℂ) • Q 17 - Q 21 + Q 14), (z * c / 2) • (Q 5 - Q 11),
    (c ^ 2 / 2) • (Q 21 - Q 14)]

set_option maxHeartbeats 4000000 in
theorem img_eq_imgGen (z c : ℂ) (x : Fin 10 → ℂ) (j : Fin 28) :
    img z c x j = imgGen z c (q x) j := by
  fin_cases j <;> simp only [img, imgGen, smul_eq_mul, Fin.isValue]

theorem map_imgGen {M N : Type*} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    (f : M →ₗ[ℂ] N) (z c : ℂ) (Q : Fin 28 → M) (j : Fin 28) :
    f (imgGen z c Q j) = imgGen z c (f ∘ Q) j := by
  fin_cases j <;> simp [imgGen, map_smul, map_add, map_sub]

theorem imgGen_mem {I : Ideal (MvPolynomial (Fin 10) ℂ)} (z c : ℂ)
    (Q : Fin 28 → MvPolynomial (Fin 10) ℂ) (hQ : ∀ j, Q j ∈ I) (j : Fin 28) :
    imgGen z c Q j ∈ I := by
  fin_cases j <;> (try simp only [imgGen, Fin.isValue, Matrix.cons_val]) <;>
    apply_rules [Submodule.smul_of_tower_mem, Submodule.add_mem, Submodule.sub_mem,
      Submodule.neg_mem]

variable {z c : ℂ} (hz : z ^ 2 = -3) (hc : c ^ 3 = 2)
include hz hc

theorem sigmaSubst_quadricPoly (j : Fin 28) :
    sigmaSubst z c (quadricPoly ℂ j) = imgGen z c (quadricPoly ℂ) j := by
  apply MvPolynomial.funext
  intro x
  rw [eval_sigmaSubst, ← aeval_eq_eval', aeval_quadricPoly, quadric_comp hz hc, img_eq_imgGen]
  have h := map_imgGen (aeval (R := ℂ) x).toLinearMap z c (quadricPoly ℂ) j
  simp only [AlgHom.toLinearMap_apply] at h
  rw [← aeval_eq_eval', h]
  congr 1
  funext k
  change q x k = aeval x (quadricPoly ℂ k)
  rw [aeval_quadricPoly]

theorem sigmaSubst_mem_quadricIdeal {p : MvPolynomial (Fin 10) ℂ} (hp : p ∈ quadricIdeal ℂ) :
    sigmaSubst z c p ∈ quadricIdeal ℂ := by
  have hle : Ideal.map (sigmaSubst z c) (quadricIdeal ℂ) ≤ quadricIdeal ℂ := by
    rw [quadricIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨j, rfl⟩, rfl⟩
    rw [sigmaSubst_quadricPoly hz hc]
    exact imgGen_mem z c _ (fun k ↦ Ideal.subset_span (Set.mem_range_self k)) j
  exact hle (Ideal.mem_map_of_mem _ hp)

theorem sigmaSubst_sigmaSubst (p : MvPolynomial (Fin 10) ℂ) :
    sigmaSubst z c (sigmaSubst z c p) = p := by
  apply MvPolynomial.funext
  intro x
  rw [eval_sigmaSubst, eval_sigmaSubst, sigma_sigma hz hc]

omit hz hc

/-- The matrix of `σ` acting on row vectors. -/
def sigmaMatrix (z c : ℂ) : Matrix (Fin 10) (Fin 10) ℂ :=
  Matrix.of fun j i ↦ if j = sigmaPerm i then sigmaCoef z c i else 0

theorem vecMul_sigmaMatrix {R : Type*} [CommRing R] [Algebra ℂ R] (x : Fin 10 → R) (i : Fin 10) :
    (x ᵥ* (sigmaMatrix z c).map (algebraMap ℂ R)) i =
      algebraMap ℂ R (sigmaCoef z c i) * x (sigmaPerm i) := by
  simp only [Matrix.vecMul, dotProduct, Matrix.map_apply, sigmaMatrix, Matrix.of_apply]
  simp [apply_ite, mul_comm]

private theorem vecMul_sigmaMatrix' (y : Fin 10 → ℂ) (a : Fin 10) :
    (y ᵥ* sigmaMatrix z c) a = sigmaCoef z c a * y (sigmaPerm a) := by
  have h := vecMul_sigmaMatrix (z := z) (c := c) (R := ℂ) y a
  have hm : (sigmaMatrix z c).map (algebraMap ℂ ℂ) = sigmaMatrix z c := by
    ext a b
    simp
  rw [hm] at h
  simpa using h

include hz hc

theorem sigmaMatrix_mul_self : sigmaMatrix z c * sigmaMatrix z c = 1 := by
  ext i k
  let v : Fin 10 → ℂ := Pi.single i 1
  have h := congrFun (sigma_sigma hz hc v) k
  rw [sigma_apply, sigma_apply] at h
  have e1 : (v ᵥ* (sigmaMatrix z c * sigmaMatrix z c)) k =
      (sigmaMatrix z c * sigmaMatrix z c) i k := by
    simp [v, Matrix.vecMul, dotProduct, Pi.single_apply]
  rw [← e1, ← Matrix.vecMul_vecMul, vecMul_sigmaMatrix', vecMul_sigmaMatrix']
  have h1 : (1 : Matrix (Fin 10) (Fin 10) ℂ) i k = v k := by
    simp [v, Matrix.one_apply, Pi.single_apply, eq_comm]
  rw [h1, ← h]

/-- `σ` as an element of `GL₁₀(ℂ)`. -/
def sigmaGL : GL (Fin 10) ℂ :=
  ⟨sigmaMatrix z c, sigmaMatrix z c, sigmaMatrix_mul_self hz hc, sigmaMatrix_mul_self hz hc⟩

omit hz hc in
theorem aeval_sigmaSubst {R : Type*} [Field R] [Algebra ℂ R] (x : Fin 10 → R)
    (p : MvPolynomial (Fin 10) ℂ) :
    aeval x (sigmaSubst z c p) = aeval (projectiveMatrixRow x (sigmaMatrix z c)) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [sigmaSubst]
  | add p r hp hr => rw [map_add, map_add, map_add, hp, hr]
  | mul_X p i hp =>
    rw [map_mul, map_mul, map_mul, hp, sigmaSubst_X, aeval_X, projectiveMatrixRow,
      vecMul_sigmaMatrix]
    simp

#print axioms sigmaSubst_mem_quadricIdeal
#print axioms sigmaSubst_sigmaSubst
#print axioms sigmaMatrix_mul_self
#print axioms aeval_sigmaSubst

end
end Paper60.Exceptional108
