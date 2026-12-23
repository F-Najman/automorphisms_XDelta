import Theorems.Thm_Representation_exists_blrDecomposition_of_spanTop_of_quadraticAnnihilation
import TauCeti.RepresentationTheory.Irreducible
import Mathlib.Topology.Instances.Matrix

/-! Comparing a higher-level oldform block with its primitive rank-two
representation by the quadratic relation on a dense set. -/

set_option autoImplicit false

namespace Paper60.OggPort

open Matrix

noncomputable section

variable {k G U W : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Group G] [TopologicalSpace G] [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
  [AddCommGroup U] [Module k U] [FiniteDimensional k U]
  [AddCommGroup W] [Module k W] [FiniteDimensional k W]

omit [CharZero k] [IsAlgClosed k] [TopologicalSpace G] [TopologicalSpace k] [T2Space k]
  [IsTopologicalRing k] [FiniteDimensional k U] [FiniteDimensional k W] in
theorem representation_quadratic_of_conjugate
    (ρ : Representation k G U) (σ : Representation k G W) (t g : G)
    (h : σ t ^ 2 - LinearMap.trace k U (ρ t) • σ t +
        LinearMap.det (ρ t) • (1 : Module.End k W) = 0) :
    σ (g * t * g⁻¹) ^ 2 - LinearMap.trace k U (ρ (g * t * g⁻¹)) • σ (g * t * g⁻¹) +
        LinearMap.det (ρ (g * t * g⁻¹)) • (1 : Module.End k W) = 0 := by
  let e := LinearMap.GeneralLinearGroup.toLinearEquiv (ρ.toHomUnits g)
  let f := LinearMap.GeneralLinearGroup.toLinearEquiv (σ.toHomUnits g)
  have he : e.conj (ρ t) = ρ (g * t * g⁻¹) := by
    simp only [map_mul]
    rfl
  have hf : f.conjAlgEquiv k (σ t) = σ (g * t * g⁻¹) := by
    simp only [map_mul]
    rfl
  have ht := LinearMap.trace_conj' (ρ t) e
  have hd := LinearMap.det_conj (ρ t) e
  change LinearMap.det (e.conj (ρ t)) = LinearMap.det (ρ t) at hd
  rw [he] at ht hd
  rw [ht, hd, ← hf]
  simpa only [map_add, map_sub, map_pow, map_smul, map_one, map_zero] using
    congrArg (f.conjAlgEquiv k) h

/-- A continuous representation satisfying the characteristic quadratic of an
irreducible rank-two representation on a dense set consists of copies of
that representation. The simultaneous oldform dimension gives the exact
number of copies. -/
theorem exists_equivariant_copies_of_quadratic_on_dense
    (ρ : Representation k G U) [ρ.IsIrreducible] (σ : Representation k G W)
    {m : ℕ} (hw : Module.finrank k W = 2 * m)
    (b : Module.Basis (Fin 2) k U) {n : ℕ} (c : Module.Basis (Fin n) k W)
    (hρ : Continuous fun g => LinearMap.toMatrix b b (ρ g))
    (hσ : Continuous fun g => LinearMap.toMatrix c c (σ g))
    {D : Set G} (hD : Dense D)
    (hquad : ∀ g ∈ D, σ g ^ 2 - LinearMap.trace k U (ρ g) • σ g +
        LinearMap.det (ρ g) • (1 : Module.End k W) = 0) :
    ∃ e : W ≃ₗ[k] (Fin m → U), ∀ g w i, e (σ g w) i = ρ g (e w i) := by
  let R : G →* Matrix (Fin 2) (Fin 2) k :=
    (LinearMap.toMatrixAlgEquiv b).toMonoidHom.comp ρ
  let S (g : G) : Matrix (Fin n) (Fin n) k := LinearMap.toMatrixAlgEquiv c (σ g)
  have ht (g : G) : trace (R g) = LinearMap.trace k U (ρ g) :=
    LinearMap.trace_eq_matrix_trace k b (ρ g) |>.symm
  have hd (g : G) : (R g).det = LinearMap.det (ρ g) := LinearMap.det_toMatrix b (ρ g)
  have hc : Continuous fun g => S g ^ 2 - trace (R g) • S g + (R g).det • (1 : Matrix (Fin n) (Fin n) k) :=
    ((hσ.pow 2).sub (hρ.matrix_trace.smul hσ)).add (hρ.matrix_det.smul continuous_const)
  have hf : ∀ g : G, σ g ^ 2 - trace (R g) • σ g +
      (R g).det • (1 : Module.End k W) = 0 := by
    intro g
    apply (LinearMap.toMatrixAlgEquiv c).injective
    simp only [map_add, map_sub, map_pow, map_smul, map_one, map_zero]
    change S g ^ 2 - trace (R g) • S g + (R g).det • (1 : Matrix (Fin n) (Fin n) k) = 0
    have hsub : D ⊆ {x | S x ^ 2 - trace (R x) • S x + (R x).det • (1 : Matrix (Fin n) (Fin n) k) = 0} := by
      intro x hx
      have hh := congrArg (LinearMap.toMatrixAlgEquiv c) (hquad x hx)
      simpa only [Set.mem_ofPred_eq, S, map_add, map_sub, map_pow, map_smul, map_one, map_zero, ht, hd] using hh
    exact closure_minimal hsub (isClosed_eq hc continuous_const) (hD g)
  have hspan : Submodule.span k (Set.range R) = ⊤ := by
    change Submodule.span k (Set.range (fun g => (LinearMap.toMatrixAlgEquiv b) (ρ g))) = ⊤
    let A := (LinearMap.toMatrixAlgEquiv b).toLinearMap
    change Submodule.span k (Set.range (fun g => A (ρ g))) = ⊤
    rw [Set.range_comp', ← Submodule.map_span, Representation.span_range_eq_top_of_isIrreducible (ρ := ρ) (by infer_instance),
      Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (LinearMap.toMatrixAlgEquiv b).surjective
  obtain ⟨j, ⟨e, he⟩⟩ := Representation.exists_blrDecomposition_of_spanTop_of_quadraticAnnihilation
    R σ (by norm_num) hspan hf
  have hj : j = m := by
    have hh := e.finrank_eq
    rw [hw, Module.finrank_pi_fintype] at hh
    simp at hh
    omega
  subst j
  let f := e.trans (LinearEquiv.piCongrRight fun _ => b.equivFun.symm)
  refine ⟨f, fun g w i => ?_⟩
  apply b.equivFun.injective
  change b.equivFun (b.equivFun.symm (e (σ g w) i)) =
    b.equivFun (ρ g (b.equivFun.symm (e w i)))
  rw [b.equivFun.apply_symm_apply, he]
  change LinearMap.toMatrix b b (ρ g) *ᵥ e w i = _
  have hmul := (ρ g).toMatrix_mulVec_repr b b (b.equivFun.symm (e w i))
  simpa only [← Module.Basis.equivFun_apply, LinearEquiv.apply_symm_apply] using hmul

#print axioms representation_quadratic_of_conjugate
#print axioms exists_equivariant_copies_of_quadratic_on_dense

end
end Paper60.OggPort
