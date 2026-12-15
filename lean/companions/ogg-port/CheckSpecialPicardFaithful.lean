import CheckPlaceFaithful
import CheckSpecializationInjective
import Theorems.Thm_AlgebraicCurve_ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable
import Theorems.Thm_AlgebraicCurve_IsCurveOver_exists_separating_transcendental
import Theorems.Thm_AlgebraicCurve_finiteDimensional_lSpace_zero_and_ell_zero_eq_one_of_isAlgClosed_of_transcendental
import Theorems.Thm_AlgebraicCurve_finiteDimensional_lSpace
import Theorems.Thm_ModularCurve_exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed

/-! Section 8. Faithfulness on the geometric special Jacobian.

If a nonidentity σ acts trivially on Pic⁰, fix a point P. For each new
moved point Q, the divisor σQ − σP − Q + P is principal. Its function has
a simple pole at Q, so adjoining Q to any effective divisor containing σP
strictly increases the dimension of its Riemann–Roch space. This contradicts
Riemann–Roch in large degree. The argument works in all characteristics. -/

set_option autoImplicit false

namespace Paper60.Specialization

open AlgebraicCurve ModularCurve
open scoped IntermediateField

section Curve

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

omit [IsAlgClosed K] in
private theorem single_nonneg (P v : Place K F) : 0 ≤ (Finsupp.single P (1 : ℤ)) v := by
  classical
  simp only [Finsupp.single_apply]
  split <;> decide

private theorem pole_of_trivial_pic0 [IsCurveOver K F] (σ : F ≃ₐ[K] F)
    (hσ : ∀ z : Pic0 K F, σ • z = z) (P Q : Place K F) :
    ∃ f : F, f ≠ 0 ∧ ∀ v : Place K F,
      v.ord f = (Finsupp.single (σ • Q) (1 : ℤ)) v - Finsupp.single (σ • P) 1 v -
        (Finsupp.single Q 1 v - Finsupp.single P 1 v) := by
  let d : Divisor.degZero (K := K) (F := F) :=
    ⟨Finsupp.single Q 1 - Finsupp.single P 1, by
      rw [Divisor.mem_degZero, map_sub, Divisor.degree_single, Divisor.degree_single,
        IsCurveOver.deg_eq_one_of_isAlgClosed, IsCurveOver.deg_eq_one_of_isAlgClosed, sub_self]⟩
  have he : Pic0.mk (Pic0.degZeroSMulHom σ d) = Pic0.mk d := hσ (Pic0.mk d)
  have hp := QuotientAddGroup.eq_iff_sub_mem.mp he
  rw [AddSubgroup.mem_addSubgroupOf, AddSubgroupClass.coe_sub, Pic0.coe_degZeroSMulHom] at hp
  change σ • (Finsupp.single Q (1 : ℤ) - Finsupp.single P 1) -
      (Finsupp.single Q 1 - Finsupp.single P 1) ∈ Divisor.principal at hp
  rw [smul_sub, Divisor.smul_single, Divisor.smul_single] at hp
  obtain ⟨f, hf, heq⟩ := hp
  exact ⟨f, hf, fun v => (heq v).symm⟩

private theorem grows_at_moved_places [IsCurveOver K F]
    [FiniteDimensional K (LSpace (0 : Divisor K F))]
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (σ : F ≃ₐ[K] F) (hne : σ ≠ 1) (hσ : ∀ z : Pic0 K F, σ • z = z)
    (P : Place K F) (n : ℕ) :
    ∃ D : Divisor K F, (∀ v, Finsupp.single (σ • P) 1 v ≤ D v) ∧
      D.degree = (n : ℤ) + 1 ∧ n + 1 ≤ ell D := by
  classical
  induction n with
  | zero =>
    let D : Divisor K F := Finsupp.single (σ • P) 1
    have h1 : (1 : F) ∈ LSpace D := by
      refine mem_riemannRochSpace_iff.mpr fun v => Or.inr ?_
      simpa only [Place.ord_one, neg_nonpos] using single_nonneg (σ • P) v
    have : Nontrivial (LSpace D) :=
      ⟨⟨⟨1, h1⟩, 0, fun h => one_ne_zero (congrArg Subtype.val h : (1 : F) = 0)⟩⟩
    have := finiteDimensional_lSpace D
    refine ⟨D, fun _ => le_rfl, ?_, Module.finrank_pos⟩
    simp [D, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
  | succ n ih =>
    obtain ⟨D, hP, hdeg, hr⟩ := ih
    obtain ⟨Q, hQ, hmov⟩ := exists_moved_place hF σ hne (insert P D.support)
    have hQP : P ≠ Q := fun h => hQ (by rw [h]; exact Finset.mem_insert_self _ _)
    have hDQ : D Q = 0 := Finsupp.notMem_support_iff.mp
      (fun h => hQ (Finset.mem_insert_of_mem h))
    let E : Divisor K F := D + Finsupp.single Q 1
    have hle (v : Place K F) : D v ≤ E v := le_add_of_nonneg_right (single_nonneg Q v)
    have hlt : LSpace D < LSpace E := by
      refine lt_of_le_not_ge (fun f hf => mem_riemannRochSpace_iff.mpr fun v =>
        (mem_riemannRochSpace_iff.mp hf v).imp_right ((neg_le_neg (hle v)).trans ·)) ?_
      intro h
      obtain ⟨f, hf, ho⟩ := pole_of_trivial_pic0 σ hσ P Q
      have hfE : f ∈ LSpace E := by
        refine mem_riemannRochSpace_iff.mpr fun v => Or.inr ?_
        change -(D v + Finsupp.single Q 1 v) ≤ v.ord f
        rw [ho]
        have := hP v
        have := single_nonneg (σ • Q) v
        have := single_nonneg P v
        omega
      have hbad := (mem_riemannRochSpace_iff.mp (h hfE) Q).resolve_left hf
      rw [ho, hDQ, Finsupp.single_eq_of_ne hmov.symm, Finsupp.single_eq_same,
        Finsupp.single_eq_of_ne hQP.symm] at hbad
      have := single_nonneg (σ • P) Q
      omega
    have := finiteDimensional_lSpace E
    have hr' : ell D < ell E := Submodule.finrank_lt_finrank_of_lt hlt
    refine ⟨E, fun v => (hP v).trans (hle v), ?_, by omega⟩
    simp only [E, map_add, hdeg, Divisor.degree_single, IsCurveOver.deg_eq_one_of_isAlgClosed]
    omega

/-- Faithfulness on geometric degree-zero divisor classes in arbitrary
characteristic, with the function field and the genus as the only hypotheses. -/
theorem eq_one_of_fixes_pic0
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hg : 2 ≤ genusFF K F) (σ : F ≃ₐ[K] F) (hσ : ∀ z : Pic0 K F, σ • z = z) : σ = 1 := by
  by_contra hne
  obtain ⟨P, _, _⟩ := exists_moved_place hF σ hne ∅
  obtain ⟨x, hx, hfin⟩ := hF
  have : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x hx
  have : Algebra.EssFiniteType K F := essFiniteType_of_transcendental_of_finiteDimensional hx hfin
  have := (finiteDimensional_lSpace_zero_and_ell_zero_eq_one_of_isAlgClosed_of_transcendental
    K x hx hfin).1
  obtain ⟨D, _, hd, hr⟩ := grows_at_moved_places ⟨x, hx, hfin⟩ σ hne hσ P (2 * genusFF K F)
  obtain ⟨t, ht, hft, hst⟩ := IsCurveOver.exists_separating_transcendental (K := K) (F := F)
  have he := ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable K t ht hft hst D
    (by omega)
  omega

theorem faithful_on_pic0
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (hg : 2 ≤ genusFF K F) :
    Function.Injective (fun σ : F ≃ₐ[K] F => fun z : Pic0 K F => σ • z) := by
  intro σ τ h
  apply inv_mul_eq_one.mp
  apply eq_one_of_fixes_pic0 hF hg
  intro z
  rw [mul_smul, ← show σ • z = τ • z from congrFun h z, inv_smul_smul]

end Curve

/-- Section 8, faithfulness of the action on the geometric special Jacobian.
Here the constants can be any algebraically closed field of the good characteristic. -/
theorem special_fibre_faithful (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (K : Type) [Field K] [IsAlgClosed K] [CharP K ℓ] :
    Function.Injective (fun σ : xHFunctionFieldC K N Δ ≃ₐ[K] xHFunctionFieldC K N Δ =>
      fun z : Pic0 K (xHFunctionFieldC K N Δ) => σ • z) := by
  have : (CohCarrier.GammaH N Δ).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH N Δ)
  obtain ⟨x, _, ht, hf⟩ := exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
    K _ (translation_mem_GammaH N Δ)
  apply faithful_on_pic0 ⟨x, ht, hf⟩
  change 2 ≤ genusFF K (xHFunctionFieldC K N Δ)
  rwa [genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd N Δ hℓ K,
    genusFF_eq_analyticGenus]

#print axioms eq_one_of_fixes_pic0
#print axioms faithful_on_pic0
#print axioms special_fibre_faithful

end Paper60.Specialization
