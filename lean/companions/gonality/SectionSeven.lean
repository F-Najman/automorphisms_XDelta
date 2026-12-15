import HeckeApplications
import Paper60.SectionSeven.Brandt.Coverage
import Paper60.SectionSeven.Ribet
import Paper60.SectionSeven.CM
import Paper60.SectionSeven.X1

/-!
# The good-prime alternative for Section 7

We work on the compact complex curve used by the automorphisms project.
The alternatives below give the strict inequalities in Proposition 4.1(a,c).
The CM inequality is separate and is included for squarefree X₀.
-/

namespace Paper60.GonalityBridge

open CongruenceSubgroup TauCeti TauCeti.RiemannSurface Levels SectionSeven
open CharacterHeckeWork.ResidualTraceAssembly CMBridgeWork.DimensionBridge
open CMBridgeWork.IdealCharacters
open scoped MatrixGroups

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)

/-- The trace branch is proved simultaneously for every intermediate subgroup. -/
def gonalityOrTrace (p : ℕ) : Prop :=
  2 * (p + 1) < gonality ℂ (MeromorphicFunction X) ∨ StrictTraceDelta N p

theorem strict_gammaDelta_of_pointCount (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hb : pointCountBound N Δ.index) :
    2 * (leastMissingPrime N + 1) < gonality ℂ (MeromorphicFunction X) := by
  obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
  let : Fact (leastMissingPrime N).Prime := ⟨hp⟩
  exact strict_of_pointCount hp hb (goodPrime_gammaDelta N _ Δ hs hg)

/-- The strict gonality or trace condition, without an exceptional set. -/
theorem sectionSeven_complete (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p := by
  rcases numericalAbove200_complete hn Δ.index_pos with h | ⟨p, hp, hg, ht⟩
  · obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
    exact ⟨_, hp, hg, Or.inl (strict_gammaDelta_of_pointCount Δ hs h)⟩
  · exact ⟨p, hp, hg, Or.inr ht⟩

/-- Both numerical inputs for the full diamond quotient at squarefree levels. -/
theorem squarefree_X0_numerical_complete (hn : 200 < N) (hsq : Squarefree N) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) ∧
      ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace (N := N) ⊤ p :=
  ⟨cm_inequality_gamma0_of_squarefree N hn hsq,
    sectionSeven_complete (N := N) ⊤ (Subgroup.mem_top _) hn⟩

/-- For the general CM inequality the modulus input is still required. -/
theorem numerical_complete_of_ribetModulus (hr : RibetModulus)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) (hex : N ∉ exactLevels) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) ∧
      ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p :=
  ⟨cm_inequality_gammaDelta_of_ribetModulus hr N hn hex Δ hs,
    sectionSeven_complete Δ hs hn⟩

/-- The only pairs above 500 where the least-prime estimate needs a supplement
are the eight index-one pairs and the single index-two pair at 630. -/
theorem strict_gammaDelta_above_500 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 500 < N)
    (h1 : Δ.index = 1 → N ∉ largeTraceLevels) (h2 : Δ.index = 2 → N ≠ 630) :
    2 * (leastMissingPrime N + 1) < gonality ℂ (MeromorphicFunction X) := by
  apply strict_gammaDelta_of_pointCount Δ hs
  by_contra hb
  rcases (largeLevelPairs_iff hn Δ.index_pos).mp hb with ⟨hi, h⟩ | ⟨hi, h⟩
  · exact h1 hi h
  · exact h2 hi h

/-- At every level above 500, the least good prime works, including all
nine pairs where the point-count estimate alone is insufficient. -/
theorem gonalityOrTrace_above_500 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 500 < N) :
    gonalityOrTrace Δ (leastMissingPrime N) :=
  (largeLevels hn Δ.index_pos).imp_left (strict_gammaDelta_of_pointCount Δ hs)

/-- Only the full diamond quotient in the explicitly enumerated list can remain. -/
theorem sectionSeven_reduction_extra (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    (∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p) ∨ (Δ = ⊤ ∧ N ∈ outstandingX0) := by
  rcases numericalAbove200_extra hn Δ.index_pos with h | ⟨p, hp, hg, ht⟩ | ⟨hi, hm⟩
  · obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
    exact Or.inl ⟨_, hp, hg, Or.inl (strict_gammaDelta_of_pointCount Δ hs h)⟩
  · exact Or.inl ⟨p, hp, hg, Or.inr ht⟩
  · exact Or.inr ⟨Subgroup.index_eq_one.mp hi, hm⟩

/-- Only the full diamond quotient at one of the 65 remaining levels can remain. -/
theorem sectionSeven_reduction_refined (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    (∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p) ∨ (Δ = ⊤ ∧ N ∈ openX0) := by
  rcases numericalAbove200_refined hn Δ.index_pos with h | ⟨p, hp, hg, ht⟩ | ⟨hi, hm⟩
  · obtain ⟨hp, hg⟩ := leastMissingPrime_spec (NeZero.ne N)
    exact Or.inl ⟨_, hp, hg, Or.inl (strict_gammaDelta_of_pointCount Δ hs h)⟩
  · exact Or.inl ⟨p, hp, hg, Or.inr ht⟩
  · exact Or.inr ⟨Subgroup.index_eq_one.mp hi, hm⟩

/-- The earlier reduction follows by forgetting the new certificates. -/
theorem sectionSeven_reduction (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N) :
    (∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p) ∨ (Δ = ⊤ ∧ N ∈ residualX0) :=
  (sectionSeven_reduction_refined Δ hs hn).imp_right fun h ↦
    ⟨h.1,(List.mem_filter.mp h.2).1⟩

theorem gonalityOrTrace_intermediate (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 200 < N)
    (hne : Δ ≠ ⊤) : ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p :=
  (sectionSeven_reduction Δ hs hn).resolve_right (fun h => hne h.1)

theorem gonalityOrTrace_above_438 (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 438 < N) :
    ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p := by
  refine (sectionSeven_reduction Δ hs (by omega)).resolve_right fun h => ?_
  have hb := of_decide_eq_true (List.all_eq_true.mp residualX0_spec.2.2.2 N h.2)
  omega

/-- Once each character in the annihilator of Δ satisfies the indicated bound,
the two numerical conditions in Proposition 4.1(a,c) hold for this curve. -/
theorem intermediate_numerical_of_character_bounds (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hn : 200 < N) (hne : Δ ≠ ⊤) (hchars : ∀ χ : deltaCharacters Δ,
      2 * Module.finrank ℂ (cmSubspace N χ.val) + 1 < Analytic.genus (Gamma0 N)) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) ∧
      ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace Δ p :=
  ⟨cm_inequality_gammaDelta_of_character_bounds N Δ hs hchars,
    gonalityOrTrace_intermediate Δ hs hn hne⟩

/-- The actual CM cusp-space inequality and either strict numerical inequality of
Proposition 4.1(a,c) for the full diamond quotient at squarefree level. -/
theorem squarefree_X0_numerical_extra (hn : 200 < N) (hsq : Squarefree N)
    (hex : N ∉ outstandingX0) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) ∧
      ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace (N := N) ⊤ p := by
  refine ⟨cm_inequality_gamma0_of_squarefree N hn hsq, ?_⟩
  exact (sectionSeven_reduction_extra (N := N) ⊤ (Subgroup.mem_top _) hn).resolve_right
    (fun h => hex h.2)

/-- The actual CM cusp-space inequality and either strict numerical inequality of
Proposition 4.1(a,c) for the full diamond quotient at squarefree level. -/
theorem squarefree_X0_numerical_refined (hn : 200 < N) (hsq : Squarefree N)
    (hex : N ∉ openX0) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) ∧
      ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace (N := N) ⊤ p := by
  refine ⟨cm_inequality_gamma0_of_squarefree N hn hsq, ?_⟩
  exact (sectionSeven_reduction_refined (N := N) ⊤ (Subgroup.mem_top _) hn).resolve_right
    (fun h => hex h.2)

theorem squarefree_X0_numerical (hn : 200 < N) (hsq : Squarefree N)
    (hex : N ∉ residualX0) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) ∧
      ∃ p, p.Prime ∧ ¬ p ∣ N ∧ gonalityOrTrace (N := N) ⊤ p := by
  refine ⟨cm_inequality_gamma0_of_squarefree N hn hsq, ?_⟩
  exact (sectionSeven_reduction (N := N) ⊤ (Subgroup.mem_top _) hn).resolve_right
    (fun h => hex h.2)

theorem squarefree_X0_above_500 (hn : 500 < N) (hsq : Squarefree N) :
    2 * Module.finrank ℂ (cmSubspace N 1) + 1 < Analytic.genus (Gamma0 N) ∧
      gonalityOrTrace (N := N) ⊤ (leastMissingPrime N) :=
  ⟨cm_inequality_gamma0_of_squarefree N (by omega) hsq,
    gonalityOrTrace_above_500 ⊤ (Subgroup.mem_top _) hn⟩

/-- The nonexceptional large-level argument with its precise remaining CM input.
Neither an analytic spectral estimate nor a gonality assumption is required. -/
theorem numerical_above_500_of_ribetHeckeCount (hR : RibetHeckeCount)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 500 < N) (hex : N ∉ exactLevels) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) ∧
      gonalityOrTrace Δ (leastMissingPrime N) :=
  ⟨cm_inequality_gammaDelta_of_ribetHeckeCount hR N (by omega) hex Δ hs,
    gonalityOrTrace_above_500 Δ hs hn⟩

/-- The point-count branch by itself suffices for X₁ at every level above 60. -/
theorem strict_X1_above_60 (hn : 60 < N) :
    2 * (leastMissingPrime N + 1) <
      gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N (NormalizerLean.pmOne N)))) :=
  strict_gammaDelta_of_pointCount (NormalizerLean.pmOne N) (Subgroup.mem_zpowers _)
    (x1PointCount_above_60 hn)

end Paper60.GonalityBridge

namespace Paper60.Hecke

open TauCeti TauCeti.AlgebraicGeometry TauCeti.RiemannSurface GonalityBridge Levels SectionSeven
open Subgroup Subgroup.CompactifiedQuotient
open scoped MatrixGroups Manifold

noncomputable section
variable {N p : ℕ} [NeZero N] [Fact p.Prime] (Δ : Subgroup (ZMod N)ˣ)
local notation "X" => Analytic.Curve (gammaDelta N Δ)
local notation "Cusps" => Set.range (ofCusp (Γ := Analytic.projectiveGroup (gammaDelta N Δ)))
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- On the point-count branch the Picard identity already implies the
correspondence identity on every point of the compact analytic curve. -/
theorem correspondence_above_500 (hg : ¬ p ∣ N) (hp : p = leastMissingPrime N)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 500 < N)
    (h1 : Δ.index = 1 → N ∉ largeTraceLevels) (h2 : Δ.index = 2 → N ≠ 630)
    (u v : Analytic.Aut (gammaDelta N Δ))
    (hPic : (picardAction N p Δ hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v).comp (picardAction N p Δ hg)) (P : X) :
    pointDivisor N p Δ hg (u P) = WeilDivisor.pushforward v (pointDivisor N p Δ hg P) :=
  correspondence_identity N p Δ hg hs u v hPic
    (by rw [hp]; exact strict_gammaDelta_above_500 Δ hs hn h1 h2) P

/-- Cusp preservation for a conjugate pair satisfying the Picard identity,
under the explicit equivariance of the conjugating permutation. -/
theorem twisted_cusps_above_500 (hg : ¬ p ∣ N) (hp : p = leastMissingPrime N)
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (hn : 500 < N)
    (h1 : Δ.index = 1 → N ∉ largeTraceLevels) (h2 : Δ.index = 2 → N ≠ 630)
    (u v : Analytic.Aut (gammaDelta N Δ)) (σ : Equiv.Perm X)
    (hv : conjugateIterate σ u.toEquiv 1 = v.toEquiv)
    (hσ : ∀ P, pointDivisor N p Δ hg (σ P) =
      WeilDivisor.pushforward σ (pointDivisor N p Δ hg P))
    (hPic : (picardAction N p Δ hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v).comp (picardAction N p Δ hg)) :
    Set.BijOn u Cusps Cusps :=
  bijOn_cusps_of_twisted_picard Δ hg hs u v σ hv hσ hPic
    (by rw [hp]; exact strict_gammaDelta_above_500 Δ hs hn h1 h2)

/-- X₁ application without an index or numerical hypothesis. -/
theorem correspondence_X1_above_60 (hg : ¬ p ∣ N) (hp : p = leastMissingPrime N)
    (hn : 60 < N) (u v : Analytic.Aut (gammaDelta N (NormalizerLean.pmOne N)))
    (hPic : (picardAction N p (NormalizerLean.pmOne N) hg).comp (analyticBiholomorphPicZero u) =
      (analyticBiholomorphPicZero v).comp (picardAction N p (NormalizerLean.pmOne N) hg))
    (P : Analytic.Curve (gammaDelta N (NormalizerLean.pmOne N))) :
    pointDivisor N p (NormalizerLean.pmOne N) hg (u P) =
      WeilDivisor.pushforward v (pointDivisor N p (NormalizerLean.pmOne N) hg P) :=
  correspondence_identity N p (NormalizerLean.pmOne N) hg (Subgroup.mem_zpowers _) u v hPic
    (by rw [hp]; exact strict_X1_above_60 hn) P

end
end Paper60.Hecke
