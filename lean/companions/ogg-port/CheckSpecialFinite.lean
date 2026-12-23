import CheckSpecialPicardFaithful
import TauCeti.FieldTheory.FunctionField.Automorphism.HigherGenus
import TauCeti.FieldTheory.FunctionField.Consequences.HighDegree

/-! Compare the two function-field genera by a single large pole divisor.
This comparison works in positive characteristic as well. -/

set_option autoImplicit false

namespace Paper60.Specialization

open TauCeti Paper60.OggPort ModularCurve

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

omit [IsAlgClosed K] in
theorem single_pole_space_eq (P : Place K F) (n : ℤ) :
    AlgebraicCurve.LSpace (Finsupp.single (normalizedNativePlaceEquiv P) n) =
      riemannRochSpace (Finsupp.single P n) := by
  classical
  ext f
  rcases eq_or_ne f 0 with rfl | hf
  · exact iff_of_true (zero_mem _) (zero_mem _)
  rw [AlgebraicCurve.mem_lSpace_iff_ord, or_iff_right hf, mem_riemannRochSpace_iff_neg_le_ord hf,
    ← normalizedNativePlaceEquiv.forall_congr_right]
  refine forall_congr' fun Q => ?_
  rw [normalizedNativePlaceEquiv_ord]
  change -Finsupp.single (normalizedNativePlaceEquiv P) n (normalizedNativePlaceEquiv Q) ≤ _ ↔
    -Finsupp.single P n Q ≤ _
  simp [Finsupp.single_apply]

theorem genusFF_eq_genus (hF : IsFunctionField K F) :
    AlgebraicCurve.genusFF K F = genus K F := by
  have : Infinite (Place K F) := Place.infinite hF
  obtain ⟨P⟩ : Nonempty (Place K F) := inferInstance
  obtain ⟨x, ht, hfin⟩ := hF
  have : AlgebraicCurve.IsCurveOver K F :=
    AlgebraicCurve.isCurveOver_of_isAlgClosed_of_transcendental x ht
  have : Algebra.EssFiniteType K F :=
    AlgebraicCurve.essFiniteType_of_transcendental_of_finiteDimensional ht hfin
  obtain ⟨t, htt, hft, hst⟩ := AlgebraicCurve.IsCurveOver.exists_separating_transcendental
    (K := K) (F := F)
  let d : ℤ := 2 * (AlgebraicCurve.genusFF K F : ℤ) + 2 * (genus K F : ℤ)
  have he := AlgebraicCurve.ell_eq_degree_add_one_sub_genusFF_of_isAlgClosed_of_isSeparable
    K t htt hft hst (Finsupp.single (normalizedNativePlaceEquiv P) d)
    (by rw [AlgebraicCurve.Divisor.degree_single,
          AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed]; dsimp [d]; omega)
  have hff : IsFunctionField K F := ⟨x, ht, hfin⟩
  have hp := P.degree_eq_one_of_isAlgClosed_of_isFunctionField hff
  have hq := Divisor.dim_eq_degree_add_one_sub_genus_of_two_mul_genus_sub_one_le_degree
    hff isIntegrallyClosedIn_of_isAlgClosed (D := Finsupp.single P d)
    (by rw [Divisor.degree_single, hp]; dsimp [d]; omega)
  rw [AlgebraicCurve.Divisor.degree_single, AlgebraicCurve.IsCurveOver.deg_eq_one_of_isAlgClosed,
    AlgebraicCurve.ell, single_pole_space_eq] at he
  rw [Divisor.degree_single, hp, Divisor.dim] at hq
  omega

/-- At sufficiently large good primes the Weierstrass gaps are distinct in
the residue field, so the geometric automorphism group is finite. -/
theorem finite_special_aut (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    {ℓ : ℕ} [Fact ℓ.Prime] (hℓ : ¬ ℓ ∣ N) (hg : 2 ≤ Analytic.genus (gammaDelta N Δ))
    (hlarge : 2 * Analytic.genus (gammaDelta N Δ) ≤ ℓ)
    (K : Type) [Field K] [IsAlgClosed K] [CharP K ℓ] :
    Finite (xHFunctionFieldC K N Δ ≃ₐ[K] xHFunctionFieldC K N Δ) := by
  have : (CohCarrier.GammaH N Δ).FiniteIndex :=
    Subgroup.finiteIndex_of_le (Gamma1_le_GammaH N Δ)
  obtain ⟨x, _, ht, hf⟩ := exists_transcendental_finiteDimensional_qExpFunctionFieldC_of_isAlgClosed
    K _ (translation_mem_GammaH N Δ)
  have hF : IsFunctionField K (xHFunctionFieldC K N Δ) := ⟨x, ht, hf⟩
  rw [← genusFF_eq_analyticGenus, ← genusFF_xHFunctionFieldC_eq_genusFF_xHFunctionFieldBar_of_not_dvd
    N Δ hℓ K, genusFF_eq_genus hF] at hg hlarge
  refine finite_algEquiv_of_two_le_genus hF isIntegrallyClosedIn_of_isAlgClosed ?_ hg
  intro P i hi j hj he
  have hi' := ((P.mem_weierstrassGaps_iff i).mp hi).2.1
  have hj' := ((P.mem_weierstrassGaps_iff j).mp hj).2.1
  have hm := (CharP.natCast_eq_natCast K ℓ).mp he
  rwa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i < ℓ), Nat.mod_eq_of_lt (by omega : j < ℓ)] at hm

#print axioms single_pole_space_eq
#print axioms genusFF_eq_genus
#print axioms finite_special_aut

end Paper60.Specialization
