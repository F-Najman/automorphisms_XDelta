import Mathlib

/-! # Computing traces on invariant subspaces in a diagonal basis

Restrict all ambient coordinate functionals to a subspace and select a
basis of its dual. This selects each index whose basis vector lies in the
subspace and omits every coordinate vanishing there. The same selection
works for every diagonal operator preserving the subspace.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Paper60.OggPort.Scan

variable {V I : Type} [AddCommGroup V] [Module ℂ V] [Finite I]
  (b : Module.Basis I ℂ V)

theorem repr_diagonal (A : Module.End ℂ V) (d : I → ℂ) (ha : ∀ i, A (b i) = d i • b i)
    (x : V) (i : I) : b.repr (A x) i = d i * b.repr x i := by
  classical
  have he : (b.dualBasis i).comp A = d i • b.dualBasis i := by
    refine b.ext fun j => ?_
    rw [LinearMap.comp_apply, ha, map_smul, LinearMap.smul_apply, b.dualBasis_apply_self]
    by_cases h : j = i <;> simp [h]
  simpa only [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul, b.dualBasis_apply] using
    LinearMap.congr_fun he x

/-- Coordinates on a subspace, chosen simultaneously for all the
diagonal operators that preserve it. -/
theorem exists_trace_indices (W : Submodule ℂ V) :
    ∃ s : Finset I, s.card = Module.finrank ℂ W ∧
      (∀ i, b i ∈ W → i ∈ s) ∧ (∀ i ∈ s, ∃ w ∈ W, b.repr w i ≠ 0) ∧
      ∀ (A : Module.End ℂ V) (d : I → ℂ), (∀ i, A (b i) = d i • b i) →
        ∀ hW : ∀ x ∈ W, A x ∈ W, LinearMap.trace ℂ W (A.restrict hW) = ∑ i ∈ s, d i := by
  classical
  let : FiniteDimensional ℂ V := Module.Finite.of_basis b
  let c : I → Module.Dual ℂ W := W.subtype.dualMap ∘ b.dualBasis
  have hspan : Submodule.span ℂ (Set.range c) = ⊤ := by
    rw [show c = W.subtype.dualMap ∘ b.dualBasis from rfl, Set.range_comp,
      ← Submodule.map_span, b.dualBasis.span_eq, Submodule.map_top, LinearMap.range_eq_top]
    exact LinearMap.dualMap_surjective_of_injective W.subtype_injective
  obtain ⟨K, f, hf, hs, hi⟩ := exists_linearIndependent' ℂ c
  let : Finite K := Finite.of_injective f hf
  let : Fintype K := Fintype.ofFinite _
  let u := Module.Basis.mk hi (hs.trans hspan).ge
  let v := u.dualBasis.map (Module.evalEquiv ℂ W).symm
  have hv (x : W) (k : K) : v.repr x k = b.repr (x : V) (f k) := by
    rw [show v = u.dualBasis.map (Module.evalEquiv ℂ W).symm from rfl, Module.Basis.map_repr,
      LinearEquiv.trans_apply, LinearEquiv.symm_symm, Module.Basis.dualBasis_repr,
      show u k = c (f k) from Module.Basis.mk_apply _ _ k]
    exact b.dualBasis_apply (f k) (x : V)
  refine ⟨Finset.univ.image f, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hf, Finset.card_univ, Module.finrank_eq_card_basis v]
  · intro i hmem
    by_contra hn
    have hz : (⟨b i, hmem⟩ : W) = 0 := by
      refine v.ext_elem fun k => ?_
      have he : i ≠ f k := fun h => hn (Finset.mem_image.mpr ⟨k, Finset.mem_univ _, h.symm⟩)
      rw [hv, map_zero]
      exact (b.repr_self_apply i (f k)).trans (ite_eq_right he)
    exact b.ne_zero i (congrArg Subtype.val hz)
  · intro i hmem
    obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hmem
    refine ⟨v k, (v k).property, ?_⟩
    rw [← hv, v.repr_self_apply, ite_eq_left rfl]
    exact one_ne_zero
  · intro A d ha hW
    rw [Finset.sum_image hf.injOn, LinearMap.trace_eq_matrix_trace ℂ v, Matrix.trace]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.diag_apply, LinearMap.toMatrix_apply, hv, LinearMap.restrict_apply,
      repr_diagonal b A d ha, ← hv, v.repr_self_apply, ite_eq_left rfl, mul_one]

#print axioms exists_trace_indices

end Paper60.OggPort.Scan
