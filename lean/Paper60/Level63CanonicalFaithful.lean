import Mathlib

/-! # Faithfulness on a connected spanning projective curve

The projective fixed points of an invertible linear map form the disjoint union of
its projective eigenspaces. A connected family of fixed points lies in one of
these subspaces. Consequently a projective transformation fixing a connected,
spanning complex curve pointwise is the identity. -/

namespace Paper60.Level63.CanonicalFaithful

open Module Set Matrix
open scoped LinearAlgebra.Projectivization MatrixGroups Pointwise

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]

omit [FiniteDimensional K V] in
private theorem mem_eigenline_iff (f : End K V) (μ : K) (p : ℙ K V) :
    p ∈ (f.eigenspace μ).projectivization ↔ f p.rep = μ • p.rep := by
  conv_lhs => rw [← p.mk_rep]
  exact Module.End.mem_eigenspace_iff

/-- A connected family of fixed projective points lies in a single eigenspace.
The closed-preimage hypothesis allows either the Zariski or the analytic topology
on the parameter space. -/
theorem exists_eigenspace_of_connected {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsConnected s) (φ : X → ℙ K V) (f : End K V)
    (hf : Function.Injective f)
    (hclosed : ∀ μ : K, IsClosed (φ ⁻¹' (f.eigenspace μ).projectivization))
    (hfix : ∀ x ∈ s, Projectivization.map f hf (φ x) = φ x) :
    ∃ μ : K, φ '' s ⊆ (f.eigenspace μ).projectivization := by
  classical
  let locus (μ : K) : Set X := φ ⁻¹' (f.eigenspace μ).projectivization
  have eigen (x : X) (hx : x ∈ s) : ∃ μ : f.Eigenvalues, x ∈ locus μ := by
    have h := hfix x hx
    rw [← (φ x).mk_rep, Projectivization.map_mk, Projectivization.mk_eq_mk_iff'] at h
    obtain ⟨μ, hμ⟩ := h
    have hm := Module.End.mem_eigenspace_iff.mpr hμ.symm
    exact ⟨⟨μ, Module.End.hasEigenvalue_of_hasEigenvector ⟨hm, (φ x).rep_ne_zero⟩⟩,
      (mem_eigenline_iff ..).mpr hμ.symm⟩
  have unique {μ ν : K} {x : X} (hm : x ∈ locus μ) (hn : x ∈ locus ν) : μ = ν :=
    smul_left_injective K (φ x).rep_ne_zero <|
      ((mem_eigenline_iff ..).mp hm).symm.trans ((mem_eigenline_iff ..).mp hn)
  obtain ⟨x₀, hx₀⟩ := hs.nonempty
  obtain ⟨μ, hμ⟩ := eigen x₀ hx₀
  let rest : Set X := ⋃ ν : {ν : f.Eigenvalues // ν ≠ μ}, locus ν.val.val
  have disj {x : X} (hx : x ∈ locus μ) : x ∉ rest := by
    intro hr
    obtain ⟨ν, hν⟩ := mem_iUnion.mp hr
    exact ν.property (Subtype.ext (unique hν hx))
  have hcover : s ⊆ locus μ ∪ rest := by
    intro x hx
    obtain ⟨ν, hν⟩ := eigen x hx
    by_cases he : ν = μ
    · exact Or.inl (he ▸ hν)
    · exact Or.inr (mem_iUnion.mpr ⟨⟨ν, he⟩, hν⟩)
  have hc := isPreconnected_iff_subset_of_disjoint_closed.mp hs.isPreconnected
    (locus μ) rest (hclosed μ) (isClosed_iUnion_of_finite fun ν ↦ hclosed ν.val.val) hcover
    (eq_empty_iff_forall_notMem.mpr fun x hx ↦ disj hx.2.1 hx.2.2)
  exact ⟨μ, image_subset_iff.mpr (hc.resolve_right fun h ↦ disj hμ (h hx₀))⟩

/-- If the connected fixed-point family spans projective space, the linear map is scalar. -/
theorem eq_scalar_of_connected_fixed {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsConnected s) (φ : X → ℙ K V) (f : End K V)
    (hf : Function.Injective f)
    (hclosed : ∀ μ : K, IsClosed (φ ⁻¹' (f.eigenspace μ).projectivization))
    (hfix : ∀ x ∈ s, Projectivization.map f hf (φ x) = φ x)
    (hspan : Projectivization.Subspace.span (φ '' s) = ⊤) :
    ∃ μ : K, f = algebraMap K (End K V) μ := by
  obtain ⟨μ, hμ⟩ := exists_eigenspace_of_connected hs φ f hf hclosed hfix
  have htop : (f.eigenspace μ).projectivization = ⊤ := by
    apply top_unique
    rw [← hspan]
    exact Projectivization.Subspace.span_le_subspace_iff.mpr hμ
  have heig : f.eigenspace μ = ⊤ :=
    Submodule.projectivization.injective (htop.trans Submodule.projectivization.map_top.symm)
  refine ⟨μ, LinearMap.ext fun v ↦ ?_⟩
  exact Module.End.mem_eigenspace_iff.mp (heig ▸ Submodule.mem_top)

/-- Linear projective subspaces are analytically closed. -/
theorem isClosed_projectivization {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    [FiniteDimensional ℂ E] (W : Submodule ℂ E) :
    IsClosed (W.projectivization : Set (ℙ ℂ E)) := by
  apply Projectivization.isQuotientMap_mk'.isCoinducing.isClosed_preimage.mp
  exact W.isClosed_of_finiteDimensional.preimage continuous_subtypeVal

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- A complex projective transformation fixing a connected spanning subset pointwise
is the identity. -/
theorem pgl_eq_one_of_fixed {C : Set (ℙ ℂ (ι → ℂ))} (hc : IsConnected C)
    (hspan : Projectivization.Subspace.span C = ⊤) (g : PGL(ι, ℂ))
    (hfix : ∀ p ∈ C, g • p = p) : g = 1 := by
  obtain ⟨A, rfl⟩ := ProjGenLinGroup.mk_surjective g
  let f := Matrix.toLin' A.val
  have hf : Function.Injective f := (Matrix.GeneralLinearGroup.toLin A).toLinearEquiv.injective
  have hmap (p : ℙ ℂ (ι → ℂ)) : Projectivization.map f hf p = ProjGenLinGroup.mk A • p := by
    induction p using Projectivization.ind with | _ v hv => rfl
  obtain ⟨μ, hμ⟩ := eq_scalar_of_connected_fixed hc id f hf
    (fun μ ↦ isClosed_projectivization _) (fun x hx ↦ (hmap x).trans (hfix x hx))
    (by simpa using hspan)
  apply ProjGenLinGroup.mk_eq_one.mpr
  apply Matrix.GeneralLinearGroup.mem_center_iff_val_mem_range_scalar.mpr
  refine ⟨μ, ?_⟩
  simpa only [f, LinearMap.toMatrix'_toLin', LinearMap.toMatrix'_algebraMap] using
    (congrArg LinearMap.toMatrix' hμ).symm

/-- The setwise stabilizer acts faithfully on the complex points of a connected
spanning projective subset. -/
theorem stabilizer_toPerm_injective {C : Set (ℙ ℂ (ι → ℂ))} (hc : IsConnected C)
    (hspan : Projectivization.Subspace.span C = ⊤) :
    Function.Injective (MulAction.toPermHom (MulAction.stabilizer PGL(ι, ℂ) C) C) := by
  apply (injective_iff_map_eq_one _).mpr
  intro g hg
  apply Subtype.ext
  apply pgl_eq_one_of_fixed hc hspan
  intro p hp
  exact congrArg Subtype.val (DFunLike.congr_fun hg (⟨p, hp⟩ : C))

/-- Any subgroup preserving the subset acts faithfully via the restricted permutations. -/
theorem subgroup_toPerm_injective {C : Set (ℙ ℂ (ι → ℂ))} (hc : IsConnected C)
    (hspan : Projectivization.Subspace.span C = ⊤) {H : Subgroup PGL(ι, ℂ)}
    (hH : H ≤ MulAction.stabilizer PGL(ι, ℂ) C) :
    Function.Injective ((MulAction.toPermHom (MulAction.stabilizer PGL(ι, ℂ) C) C).comp
      (Subgroup.inclusion hH)) :=
  (stabilizer_toPerm_injective hc hspan).comp (Subgroup.inclusion_injective hH)

/-- The projective point transformation corresponding to right multiplication of row
vectors by a matrix. -/
noncomputable def rowMap (A : GL ι ℂ) (p : ℙ ℂ (ι → ℂ)) : ℙ ℂ (ι → ℂ) :=
  ProjGenLinGroup.mk (GeneralLinearGroup.transposeMulEquiv ι A).unop • p

theorem rowMap_mk (A : GL ι ℂ) (v : ι → ℂ) (hv : v ≠ 0) :
    ∃ hw : v ᵥ* A.val ≠ 0, rowMap A (Projectivization.mk ℂ v hv) =
      Projectivization.mk ℂ (v ᵥ* A.val) hw := by
  let B := (GeneralLinearGroup.transposeMulEquiv ι A).unop
  have he : B • v = v ᵥ* A.val := Matrix.mulVec_transpose _ _
  have hw : v ᵥ* A.val ≠ 0 := he ▸ (smul_ne_zero_iff_ne B).mpr hv
  exact ⟨hw, by unfold rowMap; rw [Projectivization.PGL.mk_smul_mk]; congr 1⟩

/-- Equality of row actions on the curve already identifies the projective matrix
classes. This form applies directly to the matrices in the released model. -/
theorem mk_eq_of_rowMap_eqOn {C : Set (ℙ ℂ (ι → ℂ))} (hc : IsConnected C)
    (hspan : Projectivization.Subspace.span C = ⊤) {A B : GL ι ℂ}
    (heq : EqOn (rowMap A) (rowMap B) C) : ProjGenLinGroup.mk A = ProjGenLinGroup.mk B := by
  let T (M : GL ι ℂ) := (GeneralLinearGroup.transposeMulEquiv ι M).unop
  have h := pgl_eq_one_of_fixed hc hspan ((ProjGenLinGroup.mk (T B))⁻¹ * ProjGenLinGroup.mk (T A))
    (fun p hp ↦ by rw [mul_smul]; change _ • rowMap A p = _; rw [heq hp]; exact inv_smul_smul _ _)
  have hAB : ProjGenLinGroup.mk (T A) = ProjGenLinGroup.mk (T B) := inv_mul_eq_one.mp h |>.symm
  obtain ⟨u, hu⟩ := ProjGenLinGroup.mk_eq_mk_iff.mp hAB
  apply ProjGenLinGroup.mk_eq_mk_iff.mpr
  refine ⟨u, Units.ext ?_⟩
  have hval := congrArg (fun M : GL ι ℂ ↦ M.valᵀ) hu
  simp only [Units.val_mul, GeneralLinearGroup.coe_scalar, T,
    GeneralLinearGroup.coe_unop_transposeMulEquiv, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.scalar_apply, Matrix.diagonal_transpose] at hval ⊢
  rw [← Matrix.scalar_apply] at hval ⊢
  exact (Matrix.scalar_comm (u : ℂ) (Commute.all (u : ℂ)) A.val).symm.trans hval

end Paper60.Level63.CanonicalFaithful
