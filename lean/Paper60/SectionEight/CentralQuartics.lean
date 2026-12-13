import Paper60.NextCountsWork.Level24A
import Paper60.NextCountsWork.Level24B

/-! # The two unramified double quotients at level 24 are not isomorphic

Both smooth plane quartics have dihedral projective stabilizers. We use the
homology centres computed in `L24Stab` and `L24BStab` to compare the two curves,
adapting the block argument of `L24B.col_structure` to a map between them.
A mixed term of the binary quartic on the distinguished line separates the models.
-/

namespace Paper60.SectionEight.CentralQuartics

open Matrix Complex L24

private theorem conjugate (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : IsUnit A.det) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * L24B.Gq v) (q w : Fin 3 → ℂ) (hqw : w ⬝ᵥ q = 1)
    (hT : ∀ y, L24B.Gq (y - (2 * (w ⬝ᵥ y)) • q) = L24B.Gq y) :
    (w ᵥ* A⁻¹) ⬝ᵥ (A *ᵥ q) = 1 ∧
      ∀ v, Gq (v - (2 * ((w ᵥ* A⁻¹) ⬝ᵥ v)) • (A *ᵥ q)) = Gq v := by
  have hAA : A⁻¹ * A = 1 := nonsing_inv_mul A hA
  have hAA' : A * A⁻¹ = 1 := mul_nonsing_inv A hA
  refine ⟨?_, fun v => ?_⟩
  · rw [← dotProduct_mulVec, mulVec_mulVec, hAA, one_mulVec, hqw]
  · set y := A⁻¹ *ᵥ v
    have hv : v = A *ᵥ y := by rw [mulVec_mulVec, hAA', one_mulVec]
    rw [← dotProduct_mulVec]
    change Gq (v - (2 * (w ⬝ᵥ y)) • (A *ᵥ q)) = Gq v
    have : v - (2 * (w ⬝ᵥ y)) • (A *ᵥ q) = A *ᵥ (y - (2 * (w ⬝ᵥ y)) • q) := by
      rw [mulVec_sub, mulVec_smul, ← hv]
    rw [this, hG, hT, ← hG, ← hv]

private theorem block (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det ≠ 0) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * L24B.Gq v) :
    A 1 0 = 0 ∧ A 2 0 = 0 ∧ A 0 1 = 0 ∧ A 0 2 = 0 := by
  have hU : IsUnit A.det := isUnit_iff_ne_zero.mpr hA
  have mv : ∀ v : Fin 3 → ℂ, ∀ i, (A *ᵥ v) i = A i 0 * v 0 + A i 1 * v 1 + A i 2 * v 2 :=
    fun v i => by simp [mulVec, dotProduct, Fin.sum_univ_three]
  have hdet := Matrix.det_fin_three A
  obtain ⟨hwp, hM⟩ := conjugate A hU c hG _ _ L24B.delta_homology.1 L24B.delta_homology.2
  have hc := isCenter_of_homology hwp hM
  simp only [IsCenter, mv] at hc
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, mul_one, mul_zero, add_zero] at hc
  have hZ : ∀ ζ : ℂ, ζ ^ 4 = 1 →
      (A 1 1 * ζ + A 1 2 = 0 ∧ A 2 1 * ζ + A 2 2 = 0) ∨ A 0 1 * ζ + A 0 2 = 0 := by
    intro ζ hζ
    obtain ⟨h1, h2⟩ := conjugate A hU c hG _ _ (L24B.zeta_homology hζ).1 (L24B.zeta_homology hζ).2
    have hc' := isCenter_of_homology h1 h2
    simp only [IsCenter, mv] at hc'
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_one, mul_zero, zero_add] at hc'
    rcases hc' with h | h
    · exact Or.inl ⟨h.1, h.2.1⟩
    · exact Or.inr h.1
  have hz1 := hZ 1 (by norm_num)
  have hz2 := hZ (-1) (by norm_num)
  have hz3 := hZ I (by rw [I_pow_four])
  have n12 : (1 : ℂ) - -1 ≠ 0 := by norm_num
  have n13 : (1 : ℂ) - I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have n23 : (-1 : ℂ) - I ≠ 0 := by
    intro h; have := congrArg Complex.im h; simp at this
  have killS : ∀ ζ ζ' : ℂ, ζ - ζ' ≠ 0 → (A 1 1 * ζ + A 1 2 = 0 ∧ A 2 1 * ζ + A 2 2 = 0) →
      (A 1 1 * ζ' + A 1 2 = 0 ∧ A 2 1 * ζ' + A 2 2 = 0) → False := by
    intro ζ ζ' hne h h'
    have a11 : A 1 1 = 0 := by
      have : A 1 1 * (ζ - ζ') = 0 := by linear_combination h.1 - h'.1
      exact (mul_eq_zero.mp this).resolve_right hne
    have a21 : A 2 1 = 0 := by
      have : A 2 1 * (ζ - ζ') = 0 := by linear_combination h.2 - h'.2
      exact (mul_eq_zero.mp this).resolve_right hne
    have a12 : A 1 2 = 0 := by simpa [a11] using h.1
    have a22 : A 2 2 = 0 := by simpa [a21] using h.2
    apply hA
    rw [hdet, a11, a21, a12, a22]
    ring
  have killF : A 0 0 = 0 → ∀ ζ ζ' : ℂ, ζ - ζ' ≠ 0 → A 0 1 * ζ + A 0 2 = 0 →
      A 0 1 * ζ' + A 0 2 = 0 → False := by
    intro h00 ζ ζ' hne h h'
    have a01 : A 0 1 = 0 := by
      have : A 0 1 * (ζ - ζ') = 0 := by linear_combination h - h'
      exact (mul_eq_zero.mp this).resolve_right hne
    have a02 : A 0 2 = 0 := by simpa [a01] using h
    apply hA
    rw [hdet, h00, a01, a02]
    ring
  rcases hc with ⟨h10, h20, w1, w2⟩ | ⟨h00, -⟩
  · have hAA : A⁻¹ * A = 1 := nonsing_inv_mul A hU
    have vm : ∀ j, ((![1, 0, 0] : Fin 3 → ℂ) ᵥ* A⁻¹) j = A⁻¹ 0 j := fun j => by
      simp [vecMul, dotProduct, Fin.sum_univ_three]
    simp only [vm] at w1 w2
    have e : ∀ k, (A⁻¹ * A) 0 k = A⁻¹ 0 0 * A 0 k := fun k => by
      simp [Matrix.mul_apply, Fin.sum_univ_three, w1, w2]
    have e0 := e 0
    have e1 := e 1
    have e2 := e 2
    rw [hAA] at e0 e1 e2
    simp at e0 e1 e2
    have hinv : A⁻¹ 0 0 ≠ 0 := by rintro h; rw [h] at e0; simp at e0
    exact ⟨h10, h20, e1.resolve_left hinv, e2.resolve_left hinv⟩
  · exfalso
    rcases hz1 with h1 | h1 <;> rcases hz2 with h2 | h2 <;> rcases hz3 with h3 | h3
    · exact killS _ _ n12 h1 h2
    · exact killS _ _ n12 h1 h2
    · exact killS _ _ n13 h1 h3
    · exact killF h00 _ _ n23 h2 h3
    · exact killS _ _ n23 h2 h3
    · exact killF h00 _ _ n13 h1 h3
    · exact killF h00 _ _ n12 h1 h2
    · exact killF h00 _ _ n12 h1 h2

/-- There is no projective change of variables from the quartic for {±1, ±5}
to the quartic for {±1, ±7}. -/
theorem not_equivalent (A : Matrix (Fin 3) (Fin 3) ℂ) (hA : A.det ≠ 0) (c : ℂ)
    (hG : ∀ v, Gq (A *ᵥ v) = c * L24B.Gq v) : False := by
  obtain ⟨h10, h20, h01, h02⟩ := block A hA c hG
  have ha : A 0 0 ≠ 0 := by
    intro h
    apply hA
    rw [Matrix.det_fin_three, h10, h20, h]
    ring
  have ev : ∀ x s t : ℂ, Gq (A *ᵥ ![x, s, t]) = c * L24B.Gq ![x, s, t] := fun x s t => hG _
  have e100 := ev 1 0 0
  have e010 := ev 0 1 0
  have e001 := ev 0 0 1
  have e110 := ev 1 1 0
  have e101 := ev 1 0 1
  have e011 := ev 0 1 1
  simp [Gq, L24B.Gq, mulVec, dotProduct, Fin.sum_univ_three, h10, h20, h01, h02]
    at e100 e010 e001 e110 e101 e011
  have u : A 1 1 * A 2 1 = 0 := by
    apply (mul_eq_zero.mp (show A 0 0 ^ 2 * (A 1 1 * A 2 1) = 0 from ?_)).resolve_left
      (pow_ne_zero 2 ha)
    linear_combination (-e110 + e100 + e010) / 4
  have v : A 1 2 * A 2 2 = 0 := by
    apply (mul_eq_zero.mp (show A 0 0 ^ 2 * (A 1 2 * A 2 2) = 0 from ?_)).resolve_left
      (pow_ne_zero 2 ha)
    linear_combination (-e101 + e100 + e001) / 4
  have p : A 1 1 * A 1 2 = 0 := by
    rcases mul_eq_zero.mp u with h | h
    · simp [h]
    rcases mul_eq_zero.mp v with k | k
    · simp [k]
    exact (hA (by rw [Matrix.det_fin_three, h, k, h20]; ring)).elim
  have q : A 2 1 * A 2 2 = 0 := by
    rcases mul_eq_zero.mp u with h | h
    · rcases mul_eq_zero.mp v with k | k
      · exact (hA (by rw [Matrix.det_fin_three, h, k, h10]; ring)).elim
      · simp [k]
    · simp [h]
  have add4 (a b : ℂ) (hab : a * b = 0) : (a + b) ^ 4 = a ^ 4 + b ^ 4 := by
    rcases mul_eq_zero.mp hab with h | h <;> simp [h]
  rw [add4 _ _ p, add4 _ _ q] at e011
  apply pow_ne_zero 4 ha
  linear_combination (e100 - 3 * (e011 - e010 - e001)) / 4

end Paper60.SectionEight.CentralQuartics
