import Definitions.Def_AlgebraicCurve_ConstantReduction
import Definitions.Def_AlgebraicCurve_PlacesOverDVR
import Theorems.Thm_AlgebraicCurve_constantsAreBase_of_isAlgClosed_of_transcendental
import Theorems.Thm_AlgebraicCurve_isCurveOver_of_isAlgClosed_of_transcendental
import Theorems.Thm_AlgebraicCurve_Place_min_ord_le_ord_add

/-!
# Faithfulness of the action on geometric places

For a nonconstant function f, each f − a has a zero and different constants
give disjoint sets of zeros. If an automorphism moves f, any fixed place
among those zeros is a zero of σ f − f. There are only finitely many.
-/

set_option autoImplicit false

namespace Paper60.Specialization

open AlgebraicCurve
open scoped IntermediateField

variable {K F : Type} [Field K] [IsAlgClosed K] [Field F] [Algebra K F]

omit [IsAlgClosed K] in
private theorem ord_sub_pos (P : Place K F) {x y : F}
    (hx : 0 < P.ord x) (hy : 0 < P.ord y) (hne : x - y ≠ 0) :
    0 < P.ord (x - y) := by
  have hx0 : x ≠ 0 := by
    rintro rfl
    simp at hx
  have hy0 : y ≠ 0 := by
    rintro rfl
    simp at hy
  rw [sub_eq_add_neg] at hne ⊢
  exact lt_of_lt_of_le (lt_min hx (by rwa [P.ord_neg]))
    (P.min_ord_le_ord_add hx0 (neg_ne_zero.mpr hy0) hne)

private theorem exists_zero_places
    (hF : ∃ t : F, Transcendental K t ∧ FiniteDimensional K⟮t⟯ F)
    {f : F} (hf : ∀ a : K, f ≠ algebraMap K F a) :
    ∃ v : K → Place K F, Function.Injective v ∧
      ∀ a : K, 0 < (v a).ord (f - algebraMap K F a) := by
  obtain ⟨t, ht, hfin⟩ := hF
  have hc := constantsAreBase_of_isAlgClosed_of_transcendental t ht
  have hz (a : K) : ∃ P : Place K F, 0 < P.ord (f - algebraMap K F a) := by
    by_contra! h
    have hm : (f - algebraMap K F a)⁻¹ ∈ LSpace (0 : Divisor K F) := by
      refine mem_lSpace_iff_ord.mpr (Or.inr fun P => ?_)
      rw [Place.ord_inv, Finsupp.zero_apply]
      exact neg_le_neg (h P)
    rw [hc] at hm
    obtain ⟨b, hb⟩ := LinearMap.mem_range.mp hm
    rw [Algebra.linearMap_apply] at hb
    apply hf (b⁻¹ + a)
    rw [map_add, map_inv₀, hb, inv_inv, sub_add_cancel]
  choose v hv using hz
  refine ⟨v, ?_, hv⟩
  intro a b hab
  by_contra hne
  have ha := hv a
  rw [hab] at ha
  have he : (f - algebraMap K F a) - (f - algebraMap K F b) = algebraMap K F (b - a) := by
    rw [map_sub]
    ring
  have hba := sub_ne_zero.mpr (Ne.symm hne)
  have hp := ord_sub_pos (v b) ha (hv b)
    (by rw [he]; exact (map_ne_zero _).mpr hba)
  rw [he, ConstantReduction.ord_algebraMap (v b) hba] at hp
  exact lt_irrefl _ hp

/-- A one-variable function field over an algebraically closed field has
infinitely many geometric places. -/
theorem infinite_places
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F) :
    Infinite (Place K F) := by
  obtain ⟨x, ht, hfin⟩ := hF
  have hnc (a : K) : x ≠ algebraMap K F a := by
    rintro rfl
    exact ht (isAlgebraic_algebraMap a)
  obtain ⟨v, hv, _⟩ := exists_zero_places ⟨x, ht, hfin⟩ hnc
  exact Infinite.of_injective v hv

/-- A nonidentity automorphism moves a place outside any prescribed
finite set, in arbitrary characteristic. -/
theorem exists_moved_place
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (σ : F ≃ₐ[K] F) (hne : σ ≠ 1) (S : Finset (Place K F)) :
    ∃ P ∉ S, σ • P ≠ P := by
  classical
  obtain ⟨f, hf⟩ : ∃ f : F, σ f ≠ f := by
    by_contra! h
    exact hne (AlgEquiv.ext h)
  have hnc (a : K) : f ≠ algebraMap K F a := by
    rintro rfl
    exact hf (σ.commutes a)
  obtain ⟨v, hv, hz⟩ := exists_zero_places hF hnc
  obtain ⟨x, ht, hfin⟩ := hF
  have : IsCurveOver K F := isCurveOver_of_isAlgClosed_of_transcendental x ht
  have : HasPrincipalDivisors K F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨D, hD, _⟩ := HasPrincipalDivisors.exists_divisor (K := K) _ (sub_ne_zero.mpr hf)
  obtain ⟨a, ha⟩ := ((S ∪ D.support).finite_toSet.preimage hv.injOn).exists_notMem
  change v a ∉ S ∪ D.support at ha
  refine ⟨v a, fun h => ha (Finset.mem_union.mpr (Or.inl h)), ?_⟩
  intro hfixed
  have ho := Place.ord_smul σ (v a) (f - algebraMap K F a)
  rw [hfixed, map_sub, σ.commutes] at ho
  have hsub : σ f - algebraMap K F a - (f - algebraMap K F a) = σ f - f := by ring
  have hp := ord_sub_pos (v a) (ho.symm ▸ hz a) (hz a) (by rw [hsub]; exact sub_ne_zero.mpr hf)
  rw [hsub, ← hD] at hp
  exact ha (Finset.mem_union.mpr (Or.inr (Finsupp.mem_support_iff.mpr hp.ne')))

/-- The action of geometric automorphisms on places is faithful. -/
theorem eq_one_of_fixes_places
    (hF : ∃ x : F, Transcendental K x ∧ FiniteDimensional K⟮x⟯ F)
    (σ : F ≃ₐ[K] F) (hσ : ∀ P : Place K F, σ • P = P) : σ = 1 := by
  by_contra hne
  obtain ⟨P, _, hP⟩ := exists_moved_place hF σ hne ∅
  exact hP (hσ P)

#print axioms infinite_places
#print axioms exists_moved_place
#print axioms eq_one_of_fixes_places

end Paper60.Specialization
