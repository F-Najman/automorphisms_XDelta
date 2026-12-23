import CheckSelfTwistComparison
import CheckGeneralSelfTwistClassical
import CheckGeneralGonalityCriterion
import CheckSquarefreeTateSelfTwist

/-! # The modularity criterion in terms of classical quadratic twists

Count old copies of the classical primitive forms fixed by a nontrivial
quadratic Dirichlet twist. One counts a copy only once, independently of
the choice of a character witnessing the twist.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface
open scoped Manifold TensorProduct

noncomputable section

variable {M : ℕ} [NeZero M] {S : Set ℕ} {p : ℕ} [Fact p.Prime] {hS : S.Finite}
variable (ℓ : ℕ) [Fact ℓ.Prime]

section General

variable {H : Subgroup (ZMod M)ˣ}
variable {k : Type} [Field k] [CharZero k] [IsAlgClosed k]
  [Algebra ℤ_[p] k] [Algebra ℚ_[p] k] [IsScalarTower ℤ_[p] ℚ_[p] k]
  [TopologicalSpace k] [T2Space k] [IsTopologicalRing k]
local notation "I" => IntermediateTateEigencharacters M H S p k
local notation "Γ" => gammaDelta M H
local notation "X" => Analytic.Curve Γ
variable (P : (a : IntermediateTateEigencharacters M H S p k) → IntermediateTatePrimitivePacket
    (M := M) (H := H) (S := S) (p := p) (k := k) hS a)

abbrev ClassicalSelfTwistCopies :=
  {i : Σ a : I, Fin (P a).copies // HasQuadraticDirichletSelfTwist (P i.1).form}

theorem card_selfTwistCopies_eq_classical
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep) :
    Nat.card (SelfTwistCopies P) = Nat.card (ClassicalSelfTwistCopies P) :=
  Nat.card_congr (Equiv.subtypeEquivRight fun i =>
    (P i.1).hasQuadraticSelfTwist_iff_hasQuadraticDirichletSelfTwist hc (hi i.1))

local instance : CompactSpace X :=
  (gammaDelta M H).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem modular_of_few_classicalSelfTwists
    (hc : Continuous (algebraMap ℤ_[p] k))
    (hi : ∀ a, Representation.IsIrreducible (V := (P a).Space) (P a).rep)
    (hsmall : 2 * Nat.card (ClassicalSelfTwistCopies P) < Analytic.genus Γ - 1)
    (hg : ¬ ℓ ∣ M) (hs : (-1 : (ZMod M)ˣ) ∈ H)
    (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction X)) :
    ∀ u : Analytic.Aut Γ, Analytic.IsModular u :=
  modular_of_few_selfTwists ℓ P hc hi
    (by rwa [card_selfTwistCopies_eq_classical P hc hi]) hg hs hgon

end General

section Top

local notation "H₀" => (⊤ : Subgroup (ZMod M)ˣ)
local notation "Γ₀" => gammaDelta M H₀
variable (P : (a : IntermediateTateEigencharacters M (⊤ : Subgroup (ZMod M)ˣ) S p (PadicAlgCl p)) → IntermediateTatePrimitivePacket
    (M := M) (H := (⊤ : Subgroup (ZMod M)ˣ)) (S := S) (p := p) (k := PadicAlgCl p) hS a)

local instance : CompactSpace (Analytic.Curve Γ₀) :=
  (gammaDelta M H₀).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

theorem top_modular_of_few_classicalSelfTwists
    (hpM : ¬ p ∣ M)
    (hsmall : 2 * Nat.card (ClassicalSelfTwistCopies P) < Analytic.genus Γ₀ - 1)
    (hg : ¬ ℓ ∣ M) (hgon : 2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction (Analytic.Curve Γ₀))) :
    ∀ u : Analytic.Aut Γ₀, Analytic.IsModular u :=
  modular_of_few_classicalSelfTwists ℓ P (continuous_padicInt_algebraMap_padicAlgCl p)
    (fun a => topPacket_irreducible (P a) hpM) hsmall hg (Subgroup.mem_top _) hgon

/-- Only primitive levels divisible by a square need be inspected for X₀,
even if the ambient level has repeated factors. -/
theorem top_classicalSelfTwist_level_not_squarefree (i : ClassicalSelfTwistCopies P) :
    ¬ Squarefree (P i.val.1).level := by
  intro hsf
  obtain ⟨m, hm, ψ, B, hψ, hψ₂, hfix⟩ := i.property
  let : NeZero m := ⟨by omega⟩
  have hg := (P i.val.1).isPrimitive
  rw [(P i.val.1).nebentypus_eq_one_of_top] at hg
  exact false_of_flt_squarefree_quadraticSelfTwist hg hsf hm ψ hψ hψ₂ B hfix

end Top

#print axioms card_selfTwistCopies_eq_classical
#print axioms modular_of_few_classicalSelfTwists
#print axioms top_modular_of_few_classicalSelfTwists
#print axioms top_classicalSelfTwist_level_not_squarefree

end
end Paper60.OggPort
