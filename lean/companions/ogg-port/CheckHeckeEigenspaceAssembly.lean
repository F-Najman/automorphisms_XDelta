import Mathlib.LinearAlgebra.Eigenspace.Pi
import Mathlib.LinearAlgebra.Eigenspace.Semisimple
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.RepresentationTheory.Intertwining

/-!
# Assembly of simultaneous Hecke eigenspaces

For the Tate-module application, use the good-prime Hecke and diamond operators as
the operator family. The labels are the distinct systems of eigenvalues on that
family, so one eigenspace can contain several copies of a newform constituent.
A transported basis of simultaneous eigenvectors can supply the spanning input
for a specified family of systems of eigenvalues.
-/

open scoped BigOperators DirectSum

namespace Paper60.OggPort

variable {K A I W : Type*} [Field K] [AddCommGroup W] [Module K W]

/-- The subspace on which every operator `T a` acts by the corresponding scalar `χ a`. -/
def heckeEigenspace (T : A → Module.End K W) (χ : A → K) : Submodule K W :=
  ⨅ a, (T a).eigenspace (χ a)

theorem mem_heckeEigenspace_iff {T : A → Module.End K W} {χ : A → K} {x : W} :
    x ∈ heckeEigenspace T χ ↔ ∀ a, T a x = χ a • x := by
  simp only [heckeEigenspace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff]

/-- Distinct systems of eigenvalues give independent simultaneous eigenspaces. -/
theorem heckeEigenspace_iSupIndep (T : A → Module.End K W) (χ : I → A → K)
    (hχ : Function.Injective χ) : iSupIndep (fun i ↦ heckeEigenspace T (χ i)) :=
  (iSupIndep.iInf (fun a ↦ (T a).eigenspace) (fun a ↦ (T a).eigenspaces_iSupIndep)).comp hχ

/-- An endomorphism commuting with the Hecke operators preserves each simultaneous eigenspace. -/
theorem heckeEigenspace_mapsTo {T : A → Module.End K W} {χ : A → K} {u : Module.End K W}
    (hu : ∀ a, Commute (T a) u) : Set.MapsTo u (heckeEigenspace T χ) (heckeEigenspace T χ) := by
  intro x hx
  change x ∈ heckeEigenspace T χ at hx
  change u x ∈ heckeEigenspace T χ
  rw [mem_heckeEigenspace_iff] at hx ⊢
  intro a
  calc
    T a (u x) = u (T a x) :=
      congrArg (fun f : Module.End K W ↦ f x) (hu a).eq
    _ = χ a • u x := by rw [hx a, map_smul]

/-- If each operator in a commuting family splits, their simultaneous eigenspaces span. -/
theorem heckeEigenspace_iSup_eq_top_of_split [FiniteDimensional K W]
    (T : A → Module.End K W) (hcomm : Pairwise fun a b ↦ Commute (T a) (T b))
    (hsplit : ∀ a, (⨆ μ : K, (T a).eigenspace μ) = ⊤) :
    (⨆ χ : A → K, heckeEigenspace T χ) = ⊤ := by
  have heq (a : A) : (T a).eigenspace = (T a).maxGenEigenspace :=
    ((T a).independent_maxGenEigenspace.le_iff_eq_of_iSup_eq_top (hsplit a)).mp
      (fun _ ↦ (T a).eigenspace_le_maxGenEigenspace)
  have hmax (a : A) : (⨆ μ : K, (T a).maxGenEigenspace μ) = ⊤ := by
    rw [← heq a]
    exact hsplit a
  have heq' (a : A) (μ : K) : (T a).maxGenEigenspace μ = (T a).eigenspace μ :=
    congrFun (heq a).symm μ
  simpa only [heckeEigenspace, heq'] using
    Module.End.iSup_iInf_maxGenEigenspace_eq_top_of_iSup_maxGenEigenspace_eq_top_of_commute
      T hcomm hmax

/-- A commuting family of semisimple operators over an algebraically closed field splits
simultaneously. -/
theorem heckeEigenspace_iSup_eq_top_of_isSemisimple [IsAlgClosed K] [FiniteDimensional K W]
    (T : A → Module.End K W) (hcomm : Pairwise fun a b ↦ Commute (T a) (T b))
    (hss : ∀ a, (T a).IsSemisimple) :
    (⨆ χ : A → K, heckeEigenspace T χ) = ⊤ :=
  heckeEigenspace_iSup_eq_top_of_split T hcomm fun a ↦ (hss a).iSup_eigenspace_eq_top

/-- If each basis vector has one of the specified systems of eigenvalues, the corresponding
simultaneous eigenspaces span. -/
theorem heckeEigenspace_iSup_eq_top_of_basis {J : Type*} (T : A → Module.End K W)
    (χ : I → A → K) (b : Module.Basis J K W) (label : J → I)
    (hb : ∀ j a, T a (b j) = χ (label j) a • b j) :
    (⨆ i, heckeEigenspace T (χ i)) = ⊤ := by
  refine top_unique ?_
  rw [← b.span_eq]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨j, rfl⟩
  exact le_iSup (fun i ↦ heckeEigenspace T (χ i)) (label j)
    (mem_heckeEigenspace_iff.mpr (hb j))

section Finite

variable [Fintype I] [DecidableEq I] [FiniteDimensional K W]
  (T : A → Module.End K W) (χ : I → A → K)

theorem heckeEigenspace_sum_finrank_of_iSup_eq_top (hχ : Function.Injective χ)
    (hspan : (⨆ i, heckeEigenspace T (χ i)) = ⊤) :
    ∑ i, Module.finrank K (heckeEigenspace T (χ i)) = Module.finrank K W := by
  rw [← Module.finrank_directSum]
  exact (LinearEquiv.ofBijective (DirectSum.coeLinearMap (fun i ↦ heckeEigenspace T (χ i)))
    (DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top
      (heckeEigenspace_iSupIndep T χ hχ) hspan)).finrank_eq

/-- The canonical sum map is an isomorphism when the eigenspaces account for the ambient
dimension. -/
noncomputable def heckeEigenspaceSumEquiv (hχ : Function.Injective χ)
    (hdim : ∑ i, Module.finrank K (heckeEigenspace T (χ i)) = Module.finrank K W) :
    (⨁ i, heckeEigenspace T (χ i)) ≃ₗ[K] W :=
  LinearEquiv.ofInjectiveOfFinrankEq
    (DirectSum.coeLinearMap (fun i ↦ heckeEigenspace T (χ i)))
    (heckeEigenspace_iSupIndep T χ hχ).dfinsupp_lsum_injective
    ((Module.finrank_directSum K (fun i ↦ heckeEigenspace T (χ i))).trans hdim)

@[simp]
theorem heckeEigenspaceSumEquiv_toLinearMap (hχ : Function.Injective χ)
    (hdim : ∑ i, Module.finrank K (heckeEigenspace T (χ i)) = Module.finrank K W) :
    (heckeEigenspaceSumEquiv T χ hχ hdim).toLinearMap =
      DirectSum.coeLinearMap (fun i ↦ heckeEigenspace T (χ i)) :=
  rfl

end Finite

section Representation

variable {G : Type*} [Monoid G] (ρ : Representation K G W)
  (T : A → Module.End K W) (hρ : ∀ g a, Commute (T a) (ρ g))

/-- The restriction of the commuting representation to one simultaneous eigenspace. -/
def heckeEigenspaceRepresentation (χ : A → K) : Representation K G (heckeEigenspace T χ) :=
  ρ.subrepresentation (heckeEigenspace T χ) (fun g ↦ heckeEigenspace_mapsTo (hρ g))

variable [Fintype I] [DecidableEq I] [FiniteDimensional K W] (χ : I → A → K)

/-- The canonical sum isomorphism is equivariant for any representation commuting with the
chosen Hecke operators. -/
noncomputable def heckeEigenspaceSumRepresentationEquiv (hχ : Function.Injective χ)
    (hdim : ∑ i, Module.finrank K (heckeEigenspace T (χ i)) = Module.finrank K W) :
    (Representation.directSum
      (fun i ↦ heckeEigenspaceRepresentation ρ T hρ (χ i))).Equiv ρ := by
  refine Representation.Equiv.mk (heckeEigenspaceSumEquiv T χ hχ hdim) (fun g ↦ ?_)
  rw [heckeEigenspaceSumEquiv_toLinearMap]
  apply DirectSum.linearMap_ext
  intro i
  apply LinearMap.ext
  intro x
  simp only [LinearMap.comp_apply, Representation.directSum_apply, DirectSum.lmap_lof,
    DirectSum.coeLinearMap_lof]
  rfl

end Representation

#print axioms heckeEigenspace_iSupIndep
#print axioms heckeEigenspace_iSup_eq_top_of_split
#print axioms heckeEigenspace_iSup_eq_top_of_isSemisimple
#print axioms heckeEigenspace_iSup_eq_top_of_basis
#print axioms heckeEigenspace_sum_finrank_of_iSup_eq_top
#print axioms heckeEigenspaceSumEquiv
#print axioms heckeEigenspaceSumRepresentationEquiv

end Paper60.OggPort
