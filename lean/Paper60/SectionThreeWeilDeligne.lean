import Paper60.SectionThreeRamification
import TauCeti.NumberTheory.LocalField.Unramified.Inertia.Finite
import TauCeti.RepresentationTheory.WeilDeligne.Local
import TauCeti.RepresentationTheory.WeilDeligne.Operations

/-!
# Conductors of Weil–Deligne twists

The finite realization of a Weil–Deligne parameter need only realize its action
on inertia. The conductor is the normalized lower-filtration sum plus the drop
from inertia invariants to inertia invariants killed by monodromy.
-/

namespace Paper60

noncomputable section

open TauCeti TauCeti.LocalFieldsRamification TauCeti.ClassFieldTheory
open scoped BigOperators Topology

private theorem scalarTwist_eq_charTwist {k G V : Type*} [Field k] [Group G]
    [AddCommGroup V] [Module k V] (ρ : Representation k G V) (χ : G →* kˣ) :
    scalarTwist ρ χ = Representation.charTwist χ ρ :=
  MonoidHom.ext fun g => by rw [scalarTwist_apply, Representation.charTwist_apply]

section Filtration

variable (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
  [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
  [Module.Finite K L]

local notation "I" => lowerRamificationGroup K L 0

private def lowerGroupsInInertia (i : ℕ) : Subgroup I :=
  (lowerRamificationGroup K L i).subgroupOf I

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Artin's lower-filtration sum for a representation defined on finite inertia. -/
noncomputable def finiteInertiaArtinConductor (ρ : Representation k I V) : ℚ :=
  (↑(∑ᶠ i : ℕ, Nat.card (lowerRamificationGroup K L i) *
      invariantCodim ρ (lowerGroupsInInertia K L i)) : ℚ) / Nat.card I

private theorem finiteInertiaArtinConductor_eq_sum (ρ : Representation k I V) (n : ℕ)
    (hn : ∀ i : ℕ, n ≤ i → lowerRamificationGroup K L i = ⊥) :
    finiteInertiaArtinConductor K L ρ =
      (weightedInvariantCodim ρ (lowerGroupsInInertia K L)
        (fun i : ℕ => Nat.card (lowerRamificationGroup K L i)) n : ℚ) / Nat.card I := by
  unfold finiteInertiaArtinConductor weightedInvariantCodim
  congr 2
  apply finsum_eq_sum_of_support_subset
  intro i hi
  change i ∈ Finset.range n
  rw [Finset.mem_range]
  by_contra hni
  exact hi (by simp [lowerGroupsInInertia, hn i (Nat.le_of_not_gt hni), invariantCodim_bot])

private theorem invariants_comp_subgroupOf (ρ : Representation k (L ≃ₐ[K] L) V)
    {S : Subgroup (L ≃ₐ[K] L)} (hS : S ≤ I) :
    Representation.invariants ((ρ.comp (I).subtype).comp (S.subgroupOf I).subtype) =
      Representation.invariants (ρ.comp S.subtype) := by
  ext x
  simp only [Representation.mem_invariants]
  constructor
  · intro hx g
    exact hx ⟨⟨g, hS g.property⟩, g.property⟩
  · intro hx g
    exact hx ⟨(g : I), g.property⟩

/-- When the inertia action comes by restriction, the inertia formula is the
ordinary Artin conductor formula for the original representation. -/
theorem finiteInertiaArtinConductor_comp_subtype (ρ : Representation k (L ≃ₐ[K] L) V) :
    finiteInertiaArtinConductor K L (ρ.comp (I).subtype) = lowerArtinConductor K L ρ := by
  unfold finiteInertiaArtinConductor lowerArtinConductor
  congr 2
  congr 1
  funext i
  unfold invariantCodim lowerGroupsInInertia
  have hle : lowerRamificationGroup K L i ≤ I :=
    lowerRamificationGroup_antitone K L (by exact_mod_cast Nat.zero_le i)
  have he := invariants_comp_subgroupOf K L ρ hle
  rw [congrArg (fun S : Submodule k V => Module.finrank k S) he]

variable [Nontrivial V] [FiniteDimensional k V]

/-- The irrelevance of the action outside inertia persists under twisting. -/
theorem finiteInertiaArtinConductor_character_le_max_of_twist [IsGalois K L]
    (ρ : Representation k I V) (χ : I →* kˣ) :
    finiteInertiaArtinConductor K L (scalarTwist (Representation.trivial k I k) χ) ≤
      max (finiteInertiaArtinConductor K L ρ) (finiteInertiaArtinConductor K L (scalarTwist ρ χ)) := by
  classical
  obtain ⟨n, hn⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  simp only [finiteInertiaArtinConductor_eq_sum K L _ n hn]
  let F := lowerGroupsInInertia K L
  let w (i : ℕ) := Nat.card (lowerRamificationGroup K L i)
  have hF : Antitone F :=
    fun _ _ h _ hg => lowerRamificationGroup_antitone K L (by exact_mod_cast h) hg
  have hchar : weightedInvariantCodim (scalarTwist (Representation.trivial k I k) χ) F w n =
      ∑ i ∈ Finset.range n, if F i ≤ χ.ker then 0 else w i := by
    unfold weightedInvariantCodim
    apply Finset.sum_congr rfl
    intro i _
    rw [invariantCodim_character]
    split_ifs <;> simp
  rw [hchar]
  have h := weighted_character_le_max_of_twist ρ χ F hF w n
  rcases le_total (weightedInvariantCodim ρ F w n)
      (weightedInvariantCodim (scalarTwist ρ χ) F w n) with hρ | hτ
  · rw [max_eq_right hρ] at h
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans (le_max_right _ _)
  · rw [max_eq_left hτ] at h
    exact (div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)).trans (le_max_left _ _)

end Filtration

section WeilDeligne

variable (K : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
variable (L : IntermediateField K (AlgebraicClosure K)) [Module.Finite K L] [IsGalois K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]

local notation "I" => lowerRamificationGroup K L 0

/-- The restriction map from absolute inertia to finite inertia. -/
def absoluteInertiaToFinite : inertiaSubgroup K →* I :=
  ((AlgEquiv.restrictNormalHom L).comp (inertiaSubgroup K).subtype).codRestrict I
    (fun g => restrictNormal_mem_lowerRamificationGroup_zero L g.property)

theorem absoluteInertiaToFinite_surjective :
    Function.Surjective (absoluteInertiaToFinite K L) := by
  intro t
  obtain ⟨g, hg, he⟩ := exists_mem_inertiaSubgroup_restrictNormal_eq L t.property
  exact ⟨⟨g, hg⟩, Subtype.ext he⟩

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- A realization of the inertial restriction of a Weil–Deligne parameter
on the inertia group of a finite Galois extension. -/
structure WeilInertiaModel (D : LocalWeilDeligneParameter K k V) where
  ρ : Representation k I V
  factors : D.r.comp (inertiaToWeil K) = ρ.comp (absoluteInertiaToFinite K L)

variable {K L} {D : LocalWeilDeligneParameter K k V}

namespace WeilInertiaModel

/-- The finite inertia model is obtained by descending along the restriction
map as soon as its kernel acts trivially. -/
def ofKerLe (D : LocalWeilDeligneParameter K k V)
    (h : (absoluteInertiaToFinite K L).ker ≤ (D.r.comp (inertiaToWeil K)).ker) :
    WeilInertiaModel K L D := by
  let f : inertiaSubgroup K →* I := absoluteInertiaToFinite K L
  have hf : Function.Surjective f := absoluteInertiaToFinite_surjective K L
  let r := Representation.asGroupHom (D.r.comp (inertiaToWeil K))
  have hr : f.ker ≤ r.ker := fun g hg => Units.ext (h hg)
  let p : {r : inertiaSubgroup K →* (Module.End k V)ˣ // f.ker ≤ r.ker} := ⟨r, hr⟩
  refine ⟨(Units.coeHom (Module.End k V)).comp (f.liftOfSurjective hf p), ?_⟩
  apply MonoidHom.ext
  intro g
  have he := f.liftOfRightInverse_comp_apply _ (Function.rightInverse_surjInv hf) p g
  exact congrArg (fun u : (Module.End k V)ˣ => (u : Module.End k V)) he.symm

/-- The finite model computes the actual subspace of inertia invariants. -/
theorem invariants_eq_absolute (A : WeilInertiaModel K L D) :
    A.ρ.invariants = Representation.invariants (D.r.comp (inertiaToWeil K)) := by
  rw [A.factors]
  ext x
  simp only [Representation.mem_invariants]
  exact ⟨fun h g => h _, fun h g => by
    obtain ⟨g', rfl⟩ := absoluteInertiaToFinite_surjective K L g
    exact h g'⟩

/-- The monodromy contribution is the dimension of `Vᴵ / (ker N)ᴵ`. -/
noncomputable def monodromyCorrection (A : WeilInertiaModel K L D) : ℕ :=
  Module.finrank k A.ρ.invariants - Module.finrank k ((A.ρ.invariants ⊓ LinearMap.ker D.N : Submodule k V))

theorem monodromyCorrection_eq_zero_of_N_eq_zero (A : WeilInertiaModel K L D)
    (hN : D.N = 0) : A.monodromyCorrection = 0 := by
  unfold monodromyCorrection
  rw [hN, LinearMap.ker_zero, inf_top_eq, Nat.sub_self]

/-- The conductor of the modeled Weil–Deligne parameter. -/
noncomputable def conductor (A : WeilInertiaModel K L D) : ℚ :=
  finiteInertiaArtinConductor K L A.ρ + A.monodromyCorrection

theorem finiteInertiaArtinConductor_le_conductor (A : WeilInertiaModel K L D) :
    finiteInertiaArtinConductor K L A.ρ ≤ A.conductor := by
  unfold conductor
  exact le_add_of_nonneg_right (by positivity)

variable (A : WeilInertiaModel K L D) (ψ : WeilGroup K →* kˣ)
  (hψ : IsOpen (ψ.ker : Set (WeilGroup K))) (χ : (L ≃ₐ[K] L) →* kˣ)
  (hχ : ∀ g : inertiaSubgroup K, ψ (inertiaToWeil K g) = χ (AlgEquiv.restrictNormal g.val L))

/-- The same finite inertia quotient models the twist when it also realizes
the inertial restriction of the twisting character. -/
def twist : WeilInertiaModel K L (D.twist ψ hψ) where
  ρ := scalarTwist A.ρ (χ.comp (I).subtype)
  factors := by
    have he : ψ.comp (inertiaToWeil K) =
        (χ.comp (lowerRamificationGroup K L 0).subtype).comp (absoluteInertiaToFinite K L) :=
      MonoidHom.ext hχ
    rw [D.twist_r, Representation.charTwist_comp, A.factors, he, scalarTwist_eq_charTwist,
      Representation.charTwist_comp]

/-- An unramified twisting character leaves the monodromy term unchanged. -/
theorem twist_monodromyCorrection_eq_of_unramified (hunram : I ≤ χ.ker) :
    (A.twist ψ hψ χ hχ).monodromyCorrection = A.monodromyCorrection := by
  have hρ : (A.twist ψ hψ χ hχ).ρ = A.ρ := by
    apply MonoidHom.ext
    intro g
    change scalarTwist A.ρ (χ.comp (I).subtype) g = A.ρ g
    rw [scalarTwist_apply]
    change (χ (g : L ≃ₐ[K] L) : k) • A.ρ g = A.ρ g
    rw [show χ g = 1 from hunram g.property]
    exact one_smul k (A.ρ g)
  unfold monodromyCorrection
  rw [hρ, D.twist_N]

variable [Nontrivial V] [FiniteDimensional k V]

/-- A common integer bound for the two Weil–Deligne conductors bounds the rank-one
Artin conductor of the twisting character. Wild ramification and monodromy are included,
and the finite Galois extension realizing the inertia actions may be nonabelian. -/
theorem artinConductorExponent_character_le_of_twist (C : ℕ)
    (hA : A.conductor ≤ C) (hT : (A.twist ψ hψ χ hχ).conductor ≤ C) :
    artinConductorExponent K L χ ≤ C := by
  apply artinConductorExponent_le_of_lowerArtinConductor_le K L χ C
  have hC := finiteInertiaArtinConductor_character_le_max_of_twist K L A.ρ (χ.comp (I).subtype)
  have hmax : max (finiteInertiaArtinConductor K L A.ρ)
      (finiteInertiaArtinConductor K L (A.twist ψ hψ χ hχ).ρ) ≤ (C : ℚ) :=
    max_le (A.finiteInertiaArtinConductor_le_conductor.trans hA)
      ((A.twist ψ hψ χ hχ).finiteInertiaArtinConductor_le_conductor.trans hT)
  have hcomp : (scalarTwist (Representation.trivial k (L ≃ₐ[K] L) k) χ).comp (I).subtype =
      scalarTwist (Representation.trivial k I k) (χ.comp (I).subtype) := by
    rw [scalarTwist_eq_charTwist, Representation.charTwist_comp, scalarTwist_eq_charTwist]
    rfl
  rw [← finiteInertiaArtinConductor_comp_subtype K L _, hcomp]
  exact hC.trans hmax

end WeilInertiaModel
end WeilDeligne

open IntermediateField in
/-- Over a characteristic-zero local field, an open Weil kernel yields a finite
Galois inertia model by restricting the Krull neighborhood basis to inertia. -/
theorem existsWeilInertiaModel (K : Type*) [Field K] [CharZero K] [ValuativeRel K]
    [TopologicalSpace K] [IsNonarchimedeanLocalField K] {k V : Type*}
    [Field k] [AddCommGroup V] [Module k V] (D : LocalWeilDeligneParameter K k V) :
    ∃ L : FiniteGaloisIntermediateField K (AlgebraicClosure K),
      letI := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L.toIntermediateField
      letI := finiteIntermediateFieldTopology K (AlgebraicClosure K) L.toIntermediateField
      letI := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
        L.toIntermediateField
      letI := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L.toIntermediateField
      Nonempty (WeilInertiaModel K L.toIntermediateField D) := by
  let J := (D.r.comp (inertiaToWeil K)).ker
  have hJ : IsOpen (J : Set (inertiaSubgroup K)) :=
    D.isOpen_ker.preimage (isOpenEmbedding_inertiaToWeil K).continuous
  obtain ⟨U, hU, hJU⟩ := isOpen_induced_iff.mp hJ
  have h1 : (1 : AlgebraicClosure K ≃ₐ[K] AlgebraicClosure K) ∈ U := by
    change (1 : inertiaSubgroup K) ∈ Subtype.val ⁻¹' U
    rw [hJU]
    exact J.one_mem
  obtain ⟨E, hfinite, hNormal, hE⟩ :=
    (krullTopology_mem_nhds_one_iff_of_normal K (AlgebraicClosure K) U).mp
      (hU.mem_nhds h1)
  have : IsGalois K E := { to_normal := hNormal }
  let L : FiniteGaloisIntermediateField K (AlgebraicClosure K) := ⟨E⟩
  refine ⟨L, ?_⟩
  let := finiteIntermediateFieldValuativeRel K (AlgebraicClosure K) L.toIntermediateField
  let := finiteIntermediateFieldTopology K (AlgebraicClosure K) L.toIntermediateField
  have := finiteIntermediateField_isNonarchimedeanLocalField K (AlgebraicClosure K)
    L.toIntermediateField
  have := finiteIntermediateField_valuativeExtension K (AlgebraicClosure K) L.toIntermediateField
  refine ⟨WeilInertiaModel.ofKerLe D ?_⟩
  intro g hg
  have hgE : AlgEquiv.restrictNormalHom E g.val = 1 :=
    congrArg Subtype.val (MonoidHom.mem_ker.mp hg)
  have hmem : g.val ∈ E.fixingSubgroup := by
    rw [← IntermediateField.restrictNormalHom_ker]
    exact hgE
  change g ∈ (J : Set (inertiaSubgroup K))
  rw [← hJU]
  exact hE hmem

end

end Paper60
