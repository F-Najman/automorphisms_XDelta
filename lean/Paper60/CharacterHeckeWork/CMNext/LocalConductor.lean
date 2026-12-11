import Paper60.SectionThreeWeilDeligne
import TauCeti.LinearAlgebra.Determinant.FiniteOrder

/-!
# Rank-two conductor obstruction to ramified quadratic twisting

A finite determinant-one action in dimension two has either two or zero invariants.
A conductor at most one therefore forces the inertial action of the Weil representation
itself to be trivial. A ramified scalar twist then has conductor at least two, regardless
of the monodromy of the original parameter.
-/

namespace Paper60

open TauCeti TauCeti.ClassFieldTheory TauCeti.LocalFieldsRamification
open scoped Topology

private theorem invariants_eq_bot_of_rank_two_of_det_eq_one
    {k G V : Type*} [Field k] [CharZero k] [Group G] [Finite G]
    [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (ρ : Representation k G V) (hrank : Module.finrank k V = 2)
    (hdet : ∀ g, (ρ g).det = 1) (hρ : ¬ ∀ g, ρ g = 1) : ρ.invariants = ⊥ := by
  have htop : ρ.invariants ≠ ⊤ := by
    intro h
    apply hρ
    intro g
    ext x
    exact (Representation.mem_invariants ρ x).mp (h ▸ Submodule.mem_top) g
  apply Submodule.finrank_eq_zero.mp
  by_contra hn
  have hlt := Submodule.finrank_lt htop
  have hdim : Module.finrank k ρ.invariants = 1 := by omega
  have hquot : Module.finrank k (V ⧸ ρ.invariants) = 1 := by
    have := Submodule.finrank_quotient_add_finrank ρ.invariants
    omega
  apply hρ
  intro g
  exact (ρ g).eq_one_of_det_eq_one_of_pow_eq_one ρ.invariants hquot
    (fun x hx ↦ (Representation.mem_invariants ρ x).mp hx g) (hdet g)
    (Nat.cast_ne_zero.mpr (orderOf_pos g).ne')
    (by rw [← map_pow, pow_orderOf_eq_one, map_one])

open scoped BigOperators in
private theorem finrank_sub_invariants_le_finiteInertiaArtinConductor
    (K L : Type*) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] [Algebra K L] [ValuativeExtension K L]
    [Module.Finite K L] [IsGalois K L] {k V : Type*} [Field k] [AddCommGroup V] [Module k V]
    (ρ : Representation k (lowerRamificationGroup K L 0) V) :
    ((Module.finrank k V - Module.finrank k ρ.invariants : ℕ) : ℚ) ≤
      finiteInertiaArtinConductor K L ρ := by
  let I := lowerRamificationGroup K L 0
  let f (i : ℕ) := Nat.card (lowerRamificationGroup K L i) *
    invariantCodim ρ ((lowerRamificationGroup K L i).subgroupOf I)
  change _ ≤ (↑(∑ᶠ i, f i) : ℚ) / Nat.card I
  have hcard : 0 < (Nat.card I : ℚ) := by exact_mod_cast (Nat.card_pos (α := I))
  apply (le_div_iff₀ hcard).mpr
  have h0 : f 0 = Nat.card I * (Module.finrank k V - Module.finrank k ρ.invariants) := by
    have hinv : Representation.invariants (ρ.comp (I.subgroupOf I).subtype) = ρ.invariants := by
      ext x
      simp only [Representation.mem_invariants]
      exact ⟨fun h g ↦ h ⟨g, g.property⟩, fun h g ↦ h g⟩
    rw [show f 0 = Nat.card I * invariantCodim ρ (I.subgroupOf I) by rfl,
      invariantCodim, hinv]
  obtain ⟨n, hn⟩ := exists_forall_lowerRamificationGroup_natCast_eq_bot K L
  have hsupport : Function.support f ⊆ ↑(Finset.range (n + 1)) := by
    intro i hi
    rw [Finset.mem_coe, Finset.mem_range]
    by_contra! hni
    apply hi
    change Nat.card (lowerRamificationGroup K L (i : ℕ)) *
      invariantCodim ρ ((lowerRamificationGroup K L (i : ℕ)).subgroupOf I) = 0
    rw [hn i (by omega), Subgroup.bot_subgroupOf, invariantCodim_bot, mul_zero]
  rw [finsum_eq_sum_of_support_subset f hsupport, mul_comm]
  exact_mod_cast h0 ▸ Finset.single_le_sum (f := f) (fun _ _ ↦ Nat.zero_le _) (by simp)

namespace WeilInertiaModel

variable {K : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]
  {L : IntermediateField K (AlgebraicClosure K)} [Module.Finite K L] [IsGalois K L]
  [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L] [ValuativeExtension K L]
  {k V : Type*} [Field k] [CharZero k] [AddCommGroup V] [Module k V] [FiniteDimensional k V]
  {D : LocalWeilDeligneParameter K k V}

/-- In dimension two with unramified determinant, a conductor at most one forces the
finite inertial action to be trivial. This permits nonzero monodromy. -/
theorem inertia_eq_one_of_rank_two_of_conductor_le_one (A : WeilInertiaModel K L D)
    (hrank : Module.finrank k V = 2) (hdet : ∀ g, (A.ρ g).det = 1)
    (hcond : A.conductor ≤ 1) : ∀ g, A.ρ g = 1 := by
  by_contra hρ
  have hinv := invariants_eq_bot_of_rank_two_of_det_eq_one A.ρ hrank hdet hρ
  have hle := (finrank_sub_invariants_le_finiteInertiaArtinConductor K L A.ρ).trans
    (A.finiteInertiaArtinConductor_le_conductor.trans hcond)
  rw [hinv, finrank_bot, Nat.sub_zero, hrank] at hle
  norm_num at hle

/-- If a two-dimensional parameter with unramified determinant has conductor at most one,
any twist by a character ramified on the finite inertia quotient has conductor at least two. -/
theorem two_le_twist_conductor_of_rank_two_of_ramified (A : WeilInertiaModel K L D)
    (hrank : Module.finrank k V = 2) (hdet : ∀ g, (A.ρ g).det = 1)
    (hcond : A.conductor ≤ 1) (θ : WeilGroup K →* kˣ)
    (hθ : IsOpen (θ.ker : Set (WeilGroup K))) (χ : (L ≃ₐ[K] L) →* kˣ)
    (hχ : ∀ g : inertiaSubgroup K, θ (inertiaToWeil K g) = χ (AlgEquiv.restrictNormal g.val L))
    (hram : ¬ lowerRamificationGroup K L 0 ≤ χ.ker) : 2 ≤ (A.twist θ hθ χ hχ).conductor := by
  let T := A.twist θ hθ χ hχ
  have hρ := A.inertia_eq_one_of_rank_two_of_conductor_le_one hrank hdet hcond
  have hinv : T.ρ.invariants = ⊥ := by
    refine le_antisymm (fun x hx ↦ ?_) bot_le
    change x = 0
    by_contra hx₀
    apply hram
    intro g hg
    have he := (Representation.mem_invariants T.ρ x).mp hx ⟨g, hg⟩
    change scalarTwist A.ρ (χ.comp (lowerRamificationGroup K L 0).subtype) ⟨g, hg⟩ x = x at he
    rw [scalarTwist_apply, hρ] at he
    change (χ g : k) • x = x at he
    apply Units.ext
    exact smul_left_injective k hx₀ (he.trans (one_smul k x).symm)
  have hle := (finrank_sub_invariants_le_finiteInertiaArtinConductor K L T.ρ).trans
    T.finiteInertiaArtinConductor_le_conductor
  rwa [hinv, finrank_bot, Nat.sub_zero, hrank, Nat.cast_ofNat] at hle

end WeilInertiaModel
end Paper60
