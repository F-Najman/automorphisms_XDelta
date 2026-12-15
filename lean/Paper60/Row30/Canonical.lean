import Paper60.Row30.Net
import TauCeti.FieldTheory.FunctionField.RiemannRoch.Automorphism
import TauCeti.FieldTheory.FunctionField.Differential.CanonicalDivisor

/-! # The action on a complete canonical system

Given a genus-sized family of independent functions with a common pole bound
of degree 2g − 2, the bound is canonical and the family spans its Riemann–Roch
space. An automorphism carries the divisor to a linearly equivalent one.
A single principal correction therefore gives an invertible change of basis.
-/

namespace Paper60.Row30
open Matrix TauCeti
set_option autoImplicit false

section
variable {K L ι : Type*} [Field K] [Field L] [Algebra K L] [Fintype ι] [DecidableEq ι]

/-- Linear independence forces nonsingularity of a matrix expressing the
transformed functions in terms of the original ones. -/
theorem det_ne_zero_of_action {r : ι → L} (hli : LinearIndependent K r)
    (σ : L ≃ₐ[K] L) {A : Matrix ι ι K} {k : L} (hk : k ≠ 0)
    (ha : ∀ i, ∑ j, A i j • r j = k * σ (r i)) : A.det ≠ 0 := by
  intro hd
  obtain ⟨v, hv, he⟩ := Matrix.exists_vecMul_eq_zero_iff.mpr hd
  apply hv
  apply funext
  apply Fintype.linearIndependent_iff.mp hli v
  apply σ.injective
  apply mul_left_cancel₀ hk
  rw [map_zero, mul_zero, map_sum, Finset.mul_sum]
  simp_rw [map_smul, mul_smul_comm, ← ha, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun j _ => ?_
  have hj : ∑ i, v i * A i j = 0 := congrFun he j
  rw [← Finset.sum_smul, hj, zero_smul]

/-- Any automorphism of the function field acts projectively in the given
canonical coordinates, over the same field of constants. -/
theorem canonical_action_of_card_eq_genus (hL : IsFunctionField K L)
    (hex : IsIntegrallyClosedIn K L) (hg : Fintype.card ι = genus K L)
    (D : Divisor K L) (hD : Divisor.degree D = 2 * (genus K L : ℤ) - 2)
    (r : ι → L) (hr : ∀ i, r i ∈ riemannRochSpace D) (hli : LinearIndependent K r)
    (σ : L ≃ₐ[K] L) :
    ∃ (A : Matrix ι ι K) (k : L), A.det ≠ 0 ∧ k ≠ 0 ∧
      ∀ i, (∑ j, A i j • r j) = k * σ (r i) := by
  have := finiteDimensional_riemannRochSpace hL D
  have hs : Submodule.span K (Set.range r) ≤ riemannRochSpace D := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i, rfl⟩
    exact hr i
  have hdim : genus K L ≤ D.dim := by
    simpa only [Divisor.dim_def, finrank_span_eq_card hli, hg] using Submodule.finrank_mono hs
  have hc := (divisorClass_eq_canonicalClass_iff hL hex D).mpr ⟨hD, hdim⟩
  have hc' : (Place.orderSystem hL).divisorClass (σ • D) = canonicalClass hL hex := by
    rw [divisorClass_eq_canonicalClass_iff, Divisor.degree_smul, Divisor.dim_smul]
    exact ⟨hD, hdim⟩
  have hspan : Submodule.span K (Set.range r) = riemannRochSpace D := by
    apply Submodule.eq_of_le_of_finrank_eq hs
    rw [finrank_span_eq_card hli, hg, ← Divisor.dim_def,
      (isRiemannRochDivisor_of_divisorClass_eq_canonicalClass hL hex hc).dim_eq hL hex]
  obtain ⟨z, hz⟩ := (Divisor.linearlyEquivalent_iff hL).mp
    ((Place.orderSystem hL).divisorClass_eq_iff.mp (hc'.trans hc.symm))
  have hrows (i : ι) : ∃ v : ι → K, (∑ j, v j • r j) = (z : L) * σ (r i) := by
    rw [← Submodule.mem_span_range_iff_exists_fun, hspan]
    have hm := mul_mem_riemannRochSpace_sub_principal hL z
      ((mem_riemannRochSpace_smul_iff σ D).mpr (hr i))
    rwa [hz, sub_sub_cancel] at hm
  choose A ha using hrows
  exact ⟨Matrix.of A, z, det_ne_zero_of_action hli σ z.ne_zero ha, z.ne_zero, ha⟩

end

/-- Genus-five version for the five coordinates of the level 30 model. -/
theorem canonical_action {L : Type*} [Field L] [Algebra ℂ L]
    (hL : IsFunctionField ℂ L) (hg : TauCeti.genus ℂ L = 5)
    (D : Divisor ℂ L) (hD : Divisor.degree D = 8)
    (r : Fin 5 → L) (hr : ∀ i, r i ∈ riemannRochSpace D) (hli : LinearIndependent ℂ r)
    (σ : L ≃ₐ[ℂ] L) :
    ∃ (A : M5) (k : L), A.det ≠ 0 ∧ k ≠ 0 ∧
      ∀ i, (∑ j, A i j • r j) = k * σ (r i) :=
  canonical_action_of_card_eq_genus hL isIntegrallyClosedIn_of_isAlgClosed
    (by simp [hg]) D (by norm_num [hg, hD]) r hr hli σ

end Paper60.Row30
