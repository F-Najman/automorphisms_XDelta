import Paper60.Level63DegreeEvaluation
import Paper60.HomogeneousEvaluation
import Paper60.LinearPolynomialSubstitution

/-! The 96 word matrices preserve homogeneous relations of every evaluation
on the released cone with the requisite rank growth. -/

namespace Paper60.Level63

open MvPolynomial Matrix HomogeneousEvaluation CanonicalGenerators CanonicalOrbit
open scoped Matrix MatrixGroups BigOperators

noncomputable section

variable {L : Type*} [Field L] [Algebra ℂ L]

private abbrev M (R : Type*) := Matrix (Fin 9) (Fin 9) R

/-- The released equations, interpreted over an arbitrary complex-algebra field. -/
def onConeOver (x : Fin 9 → L) : Prop :=
  ∀ q, (x ᵥ* (quadric q).map (algebraMap ℂ L)) ⬝ᵥ x = 0

/-- Evaluating the projected polynomial gives the original-order quadratic form. -/
theorem aeval_projectionQuadricOver_eq_quadricValueOver (q : Fin 21) (x : Fin 9 → L) :
    aeval (x ∘ projectionCoordinates) (projectionQuadricOver ℂ q) =
      (x ᵥ* (quadric q).map (algebraMap ℂ L)) ⬝ᵥ x := by
  rw [aeval_def, eval₂_eq_eval_map, map_projectionQuadricOver, eval_projectionQuadricOver]
  let e := projectionCoordinatePerm
  change (∑ i : Fin 9, ∑ j : Fin 9, (quadrics q (e i) (e j) : L) * x (e i) * x (e j)) = _
  have inner (i : Fin 9) := Equiv.sum_comp e (fun j ↦ (quadrics q i j : L) * x i * x j)
  simp_rw [inner]
  rw [Equiv.sum_comp e (fun i ↦ ∑ j : Fin 9, (quadrics q i j : L) * x i * x j)]
  simp only [Matrix.vecMul, dotProduct, Finset.sum_mul, quadric, Matrix.map_apply, map_intCast]
  rw [Finset.sum_comm]
  congr 1
  funext j
  apply Finset.sum_congr rfl
  intro i _
  rw [mul_comm (x i)]

/-- A cone vector kills the full released ideal. -/
theorem projectionIdeal_vanishes_of_onConeOver (x : Fin 9 → L) (hx : onConeOver x) :
    ∀ p ∈ projectionIdealOver ℂ, aeval (x ∘ projectionCoordinates) p = 0 := by
  have h : projectionIdealOver ℂ ≤ RingHom.ker (aeval (x ∘ projectionCoordinates)).toRingHom := by
    apply Ideal.span_le.mpr
    rintro _ ⟨q, rfl⟩
    apply RingHom.mem_ker.mpr
    exact (aeval_projectionQuadricOver_eq_quadricValueOver q x).trans (hx q)
  exact fun p hp => RingHom.mem_ker.mp (h hp)

private theorem wordGenerator_transport (a : Fin 2) (q : Fin 21) :
    ∃ c : Fin 21 → ℂ,
      (denominator : ℂ) • ((complexGenerator a : M ℂ) * quadric q * (complexGenerator a : M ℂ)ᵀ) =
        ∑ k, c k • quadric k := by
  fin_cases a
  · exact ⟨_, gen₁_transport z z_rootEquation q⟩
  · exact ⟨_, gen₂_transport z z_rootEquation q⟩

private theorem onConeOver_vecMul_of_transport (A : M ℂ)
    (h : ∀ q, ∃ c : Fin 21 → ℂ,
      (denominator : ℂ) • (A * quadric q * Aᵀ) = ∑ k, c k • quadric k)
    (x : Fin 9 → L) (hx : onConeOver x) :
    onConeOver (x ᵥ* A.map (algebraMap ℂ L)) := by
  let f := algebraMap ℂ L
  let B := A.map f
  let Q (q : Fin 21) := (quadric q).map f
  let : CharZero L := charZero_of_injective_algebraMap (algebraMap ℂ L).injective
  have hn : (denominator : L) ≠ 0 := by norm_num [denominator]
  intro q
  obtain ⟨c, hc⟩ := h q
  have he : (denominator : L) • (B * Q q * Bᵀ) = ∑ k, f (c k) • Q k := by
    have hm : B * Q q * Bᵀ = (A * quadric q * Aᵀ).map f := by
      rw [Matrix.map_mul, Matrix.map_mul]
      rfl
    rw [hm]
    ext i j
    have he := congrArg (fun N : M ℂ => f (N i j)) hc
    simpa only [Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul, Matrix.map_apply, map_mul,
      map_sum, map_intCast, Q] using he
  change ((x ᵥ* B) ᵥ* Q q) ⬝ᵥ (x ᵥ* B) = 0
  apply (mul_eq_zero.mp ?_).resolve_left hn
  nth_rw 2 [← Matrix.mulVec_transpose B x]
  rw [Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
    ← Matrix.mul_assoc B (Q q)]
  rw [← smul_eq_mul, ← smul_dotProduct, ← Matrix.vecMul_smul, he,
    Matrix.vecMul_sum, sum_dotProduct]
  simp only [Matrix.vecMul_smul, smul_dotProduct]
  exact Finset.sum_eq_zero fun k _ => by
    change f (c k) • ((x ᵥ* Q k) ⬝ᵥ x) = 0
    rw [hx k, smul_zero]

/-- Each generator preserves the released cone after scalar extension. -/
theorem generator_onConeOver (a : Fin 2) (x : Fin 9 → L) (hx : onConeOver x) :
    onConeOver (x ᵥ* ((complexGenerator a : M ℂ).map (algebraMap ℂ L))) :=
  onConeOver_vecMul_of_transport _ (wordGenerator_transport a) x hx

private theorem onConeOver_list (w : List (Fin 2)) (x : Fin 9 → L) (hx : onConeOver x) :
    onConeOver (x ᵥ* (((w.map complexGenerator).prod : M ℂ).map (algebraMap ℂ L))) := by
  induction w generalizing x with
  | nil => simpa using hx
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.map_mul, ← Matrix.vecMul_vecMul]
    exact ih _ (generator_onConeOver a x hx)

/-- The original-order word action, extended to the coefficient field. -/
def wordVector (i : Fin 96) (x : Fin 9 → L) : Fin 9 → L :=
  x ᵥ* ((wordUnit i : M ℂ).map (algebraMap ℂ L))

theorem wordVector_onConeOver (i : Fin 96) (x : Fin 9 → L) (hx : onConeOver x) :
    onConeOver (wordVector i x) :=
  onConeOver_list (word i) x hx

private def projected (A : M ℂ) : M ℂ :=
  A.submatrix projectionCoordinatePerm projectionCoordinatePerm

private theorem projected_mul (A B : M ℂ) : projected A * projected B = projected (A * B) := by
  exact Matrix.submatrix_mul_equiv A B projectionCoordinatePerm projectionCoordinatePerm
    projectionCoordinatePerm

private theorem projected_one : projected (1 : M ℂ) = 1 :=
  Matrix.submatrix_one_equiv _

private theorem projected_vecMul (x : Fin 9 → L) (A : M ℂ) :
    (x ∘ projectionCoordinates) ᵥ* (projected A).map (algebraMap ℂ L) =
      (x ᵥ* A.map (algebraMap ℂ L)) ∘ projectionCoordinates := by
  funext j
  change (∑ i : Fin 9, x (projectionCoordinatePerm i) *
      algebraMap ℂ L (A (projectionCoordinatePerm i) (projectionCoordinatePerm j))) =
    ∑ i : Fin 9, x i * algebraMap ℂ L (A i (projectionCoordinatePerm j))
  exact Equiv.sum_comp projectionCoordinatePerm
    (fun i => x i * algebraMap ℂ L (A i (projectionCoordinatePerm j)))

private theorem word_imageRank (i : Fin 96) (x : Fin 9 → L) (n : ℕ) :
    imageRank (aeval (R := ℂ) (wordVector i x ∘ projectionCoordinates)) n =
      imageRank (aeval (R := ℂ) (x ∘ projectionCoordinates)) n := by
  let A : M ℂ := wordUnit i
  let A' : M ℂ := ↑(wordUnit i)⁻¹
  have h : projected A * projected A' = 1 := by
    rw [projected_mul]
    exact (congrArg projected (wordUnit i).val_inv).trans projected_one
  have he := aeval_comp_linearSubstitution (x ∘ projectionCoordinates) (projected A)
  rw [projected_vecMul] at he
  change (aeval (R := ℂ) (x ∘ projectionCoordinates)).comp (linearSubstitution (projected A)) =
    aeval (wordVector i x ∘ projectionCoordinates) at he
  rw [← he]
  refine imageRank_comp_of_degree_surj _ _ (fun n p hp => linearSubstitution_isHomogeneous _ hp)
    (fun n p hp => ⟨linearSubstitution (projected A') p, linearSubstitution_isHomogeneous _ hp, ?_⟩) n
  change ((linearSubstitution (projected A)).comp (linearSubstitution (projected A'))) p = p
  rw [linearSubstitution_mul, h, linearSubstitution_one]
  rfl

/-- In projection order, the word preserves homogeneous evaluation relations
of a cone vector whose evaluation images have lower growth (9n-O(1)). -/
theorem word_preserves_homogeneous_relations (x : Fin 9 → L) (hx : onConeOver x)
    (c : ℕ) (hl : ∀ n, 9 * n ≤ imageRank (aeval (R := ℂ) (x ∘ projectionCoordinates)) n + c)
    (i : Fin 96) (p : MvPolynomial (Fin 9) ℂ) (d : ℕ) (hp : p.IsHomogeneous d) :
    aeval (x ∘ projectionCoordinates) p = 0 ↔
      aeval (wordVector i x ∘ projectionCoordinates) p = 0 := by
  have ht : ∀ n, 9 * n ≤ imageRank (aeval (R := ℂ) (wordVector i x ∘ projectionCoordinates)) n + c := by
    intro n
    rw [word_imageRank]
    exact hl n
  apply homogeneous_kernel_agree_of_nine_growth (projectionIdealOver ℂ)
    (aeval (x ∘ projectionCoordinates)) (aeval (wordVector i x ∘ projectionCoordinates))
    (projectionIdeal_vanishes_of_onConeOver x hx)
    (projectionIdeal_vanishes_of_onConeOver _ (wordVector_onConeOver i x hx)) c c hl ht _ hp
  intro n
  exact projectionIdealOver_hilbertFunction_le ℂ n

/-- The same vanishing statement in the original order of the canonical rows. -/
theorem word_preserves_homogeneous_relations_original (x : Fin 9 → L) (hx : onConeOver x)
    (c : ℕ) (hl : ∀ n, 9 * n ≤ imageRank (aeval (R := ℂ) (x ∘ projectionCoordinates)) n + c)
    (i : Fin 96) (p : MvPolynomial (Fin 9) ℂ) (d : ℕ) (hp : p.IsHomogeneous d) :
    aeval x p = 0 ↔ aeval (wordVector i x) p = 0 := by
  have he (v : Fin 9 → L) : (v ∘ projectionCoordinates) ∘ projectionCoordinatePerm.symm = v := by
    funext j
    change v (projectionCoordinatePerm (projectionCoordinatePerm.symm j)) = v j
    rw [Equiv.apply_symm_apply]
  simpa only [aeval_rename, he] using word_preserves_homogeneous_relations x hx c hl i
    (rename projectionCoordinatePerm.symm p) d (hp.rename_isHomogeneous)

end
end Paper60.Level63
