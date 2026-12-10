import Paper60.Level63QuotientPencil

/-! Transporting a common semi-invariant pencil through the 96 projective words. -/

namespace Paper60.Level63.QuotientPencil
open Matrix MvPolynomial CanonicalQExpansion CanonicalOrbit

noncomputable section

def value {L : Type*} [Field L] [Algebra ℂ L] (x : Fin 9 → L) : L :=
  aeval x (form numeratorTerms) / aeval x (form denominatorTerms)

theorem homogeneous_ratio_scale {L : Type*} [Field L] [Algebra ℂ L]
    (x : Fin 9 → L) (t : L) (ht : t ≠ 0) : value (t • x) = value x := by
  let v (a : Fin 31 → ℤ × (Fin 6 → Fin 9)) := MvPolynomial.map (algebraMap ℂ L) (form a)
  have he (a : Fin 31 → ℤ × (Fin 6 → Fin 9)) :
      aeval (t • x) (form a) = t^6 * aeval x (form a) := by
    simp only [aeval_def, eval₂_eq_eval_map]
    exact ((form_homogeneous a).map (algebraMap ℂ L)).eval_smul t x
  rw [value, value, he, he, mul_div_mul_left _ _ (pow_ne_zero _ ht)]

theorem value_ratios {L : Type*} [Field L] [Algebra ℂ L] (x : Fin 9 → L)
    (s : Fin 9) (hs : x s ≠ 0) : value (projectiveRatios x s) = value x := by
  have e : projectiveRatios x s = (x s)⁻¹ • x := by
    funext j
    simp [projectiveRatios, div_eq_mul_inv, mul_comm]
  exact e ▸ homogeneous_ratio_scale x _ (inv_ne_zero hs)

private theorem linearIndependent_vecMul_unit {L : Type*} [Field L] [Algebra ℂ L]
    (x : Fin 9 → L) (hx : LinearIndependent ℂ x) (A : (Matrix (Fin 9) (Fin 9) ℂ)ˣ) :
    LinearIndependent ℂ (x ᵥ* (A : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ L)) := by
  classical
  let y := x ᵥ* (A : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ L)
  have he (v : Fin 9 → ℂ) : Fintype.linearCombination ℂ y v =
      Fintype.linearCombination ℂ x ((A : Matrix (Fin 9) (Fin 9) ℂ) *ᵥ v) := by
    simp only [Fintype.linearCombination_apply, Algebra.smul_def, y, Matrix.vecMul, Matrix.mulVec,
      dotProduct, Matrix.map_apply, map_sum, map_mul]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  apply (Fintype.linearIndependent_iff).mpr
  intro v hv i
  have heq : Fintype.linearCombination ℂ x ((A : Matrix (Fin 9) (Fin 9) ℂ) *ᵥ v) =
      Fintype.linearCombination ℂ x ((A : Matrix (Fin 9) (Fin 9) ℂ) *ᵥ 0) := by
    rw [← he, ← he]
    simpa [Fintype.linearCombination_apply] using hv
  have h := hx.fintypeLinearCombination_injective heq
  have hh := congrArg (fun w : Fin 9 → ℂ ↦ ((A⁻¹ : (Matrix (Fin 9) (Fin 9) ℂ)ˣ) :
    Matrix (Fin 9) (Fin 9) ℂ) *ᵥ w) h
  simp only [Matrix.mulVec_mulVec, ← Units.val_mul, inv_mul_cancel, Units.val_one,
    Matrix.one_mulVec] at hh
  exact congrFun hh i

/-- Invariance under the two row substitutions at linearly independent points of the cone. -/
def GeneratorInvariance : Prop :=
  ∀ (a : Fin 2) (x : Fin 9 → CoverField), onConeOver x → LinearIndependent ℂ x →
    value (x ᵥ* (complexGenerator a : Matrix (Fin 9) (Fin 9) ℂ).map (algebraMap ℂ CoverField)) =
      value x

private theorem fixed_word (hg : GeneratorInvariance) (w : List (Fin 2))
    (x : Fin 9 → CoverField) (hx : onConeOver x) (hi : LinearIndependent ℂ x) :
    value (x ᵥ* (((w.map complexGenerator).prod : Matrix (Fin 9) (Fin 9) ℂ).map
      (algebraMap ℂ CoverField))) = value x := by
  induction w generalizing x with
  | nil => simp
  | cons a w ih =>
    simp only [List.map_cons, List.prod_cons, Units.val_mul, Matrix.map_mul, ← Matrix.vecMul_vecMul]
    exact (ih _ (generator_onConeOver a x hx) (linearIndependent_vecMul_unit x hi _)).trans (hg a x hx hi)

/-- The pullbacks on the actual meromorphic field fix the parameter as soon as both
matrix substitutions preserve the pencil on the cone. -/
theorem pullback_parameter (hg : GeneratorInvariance) (i : Fin 96) :
    MeromorphicComparison.comapEquiv (distinctCurveAutomorphisms i) parameter = parameter := by
  have r := (exists_distinctCurveAutomorphisms 0).choose_spec i
  have hv : wordVector i ratioCoord 0 ≠ 0 := by
    intro hz
    have H := word_preserves_homogeneous_relations_original ratioCoord ratioCoord_onCone 63
      growth_lower i (X 0) 1 (isHomogeneous_X ℂ 0)
    exact ratio_ne_zero 0 (by simpa using H.mpr (by simpa using hz))
  change MeromorphicComparison.comapEquiv (distinctCurveAutomorphisms i) (value ratioCoord) = _
  rw [← value_ratios ratioCoord 0 (ratio_ne_zero 0)]
  change MeromorphicComparison.comapEquiv (distinctCurveAutomorphisms i)
    (aeval _ (form numeratorTerms) / aeval _ (form denominatorTerms)) = _
  rw [map_div₀, show distinctCurveAutomorphisms i = (exists_distinctCurveAutomorphisms 0).choose i from rfl,
    r (form numeratorTerms), r (form denominatorTerms)]
  change value (projectiveRatios (wordVector i ratioCoord) 0) = parameter
  rw [value_ratios _ _ hv]
  exact fixed_word hg (word i) ratioCoord ratioCoord_onCone ratio_independent

theorem parameter_quotient_of_generatorInvariance (hg : GeneratorInvariance) :
    let T := IntermediateField.adjoin ℂ {parameter}
    Module.finrank T CoverField = 96 ∧ IsGalois T CoverField ∧
      Nat.card (CoverField ≃ₐ[T] CoverField) = 96 :=
  ⟨finrank_adjoin_degreeSix_ratio_eq_96 (form_homogeneous numeratorTerms)
      (form_homogeneous denominatorTerms) denominator_at_infty.1 parameter_transcendental
      distinctCurveAutomorphisms (pullback_parameter hg),
    isGalois_adjoin_degreeSix_ratio_of_fixed (form_homogeneous numeratorTerms)
      (form_homogeneous denominatorTerms) denominator_at_infty.1 parameter_transcendental
      distinctCurveAutomorphisms (pullback_parameter hg)⟩

end
end Paper60.Level63.QuotientPencil
