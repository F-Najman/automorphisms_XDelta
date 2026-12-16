import CheckIntersectionLocalChange
import CheckTraceModularity

/-! # The finite Hecke intersection in Proposition 4.1

Sum the local orders on the source of the parametrized correspondence
and group them by the input point of the Hecke operator. The remaining
trace comparison is stated with this specific geometric sum.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000

namespace Paper60.OggPort
open Function Set TauCeti TauCeti.RiemannSurface
open Paper60.GonalityBridge Paper60.Hecke
open scoped Manifold ContDiff
noncomputable section

section General

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y]

/-- Pull the incidence equation of (a, b) back by (u ∘ a, v ∘ b).
For a proper intersection, sum its orders over all points of the source. -/
def correspondenceIntersectionNumber (a b : FiniteHolomorphicMap Y X) (u v : X → X) : ℕ :=
  ∑ᶠ z, localIntersectionMultiplicity a b (u ∘ a) (v ∘ b) z

/-- Each source point over P contributes one local order, even when a is
ramified. The local equation already includes ramification of the other copy. -/
def correspondenceIntersectionMultiplicity (a b : FiniteHolomorphicMap Y X)
    (u v : X → X) (P : X) : ℕ :=
  ∑ z ∈ (a.finite_fiber P).toFinset, localIntersectionMultiplicity a b (u ∘ a) (v ∘ b) z

/-- Finiteness of the intersection on the base suffices to group the local
orders. The fibre above every common input point has positive total order. -/
theorem correspondenceIntersectionNumber_group (a b : FiniteHolomorphicMap Y X) {u v : X → X}
    (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) v)
    (h : {P | ∃ Q, Q ∈ (correspondencePointDivisor a b P).support ∧
        v Q ∈ (correspondencePointDivisor a b (u P)).support}.Finite) :
    (∀ P ∈ h.toFinset, 0 < correspondenceIntersectionMultiplicity a b u v P) ∧
      correspondenceIntersectionNumber a b u v =
        ∑ P ∈ h.toFinset, correspondenceIntersectionMultiplicity a b u v P := by
  classical
  let C := {z | ∃ y, a y = u (a z) ∧ b y = v (b z)}
  have hm (z : Y) (hz : z ∈ C) : a z ∈ h.toFinset :=
    h.mem_toFinset.mpr ⟨b z, (mem_support_correspondencePointDivisor a b _ _).mpr ⟨z, rfl, rfl⟩,
      (mem_support_correspondencePointDivisor a b _ _).mpr hz⟩
  have hc : C.Finite := (h.preimage' (f := a) (fun P _ => a.finite_fiber P)).subset
    (fun z hz => h.mem_toFinset.mp (hm z hz))
  let m := localIntersectionMultiplicity a b (u ∘ a) (v ∘ b)
  have he (z : Y) : 0 < m z ↔ z ∈ C :=
    localIntersectionMultiplicity_pos_iff a b (hu.comp a.holomorphic) (hv.comp b.holomorphic) hc z
  constructor
  · intro P hP
    obtain ⟨Q, hQ, hvQ⟩ := h.mem_toFinset.mp hP
    obtain ⟨z, rfl, rfl⟩ := (mem_support_correspondencePointDivisor a b _ _).mp hQ
    apply Finset.sum_pos' (fun _ _ => Nat.zero_le _)
    exact ⟨z, (a.finite_fiber _).mem_toFinset.mpr rfl,
      (he z).mpr ((mem_support_correspondencePointDivisor a b _ _).mp hvQ)⟩
  · let F := fun P => (a.finite_fiber P).toFinset
    have hs : support m ⊆ ↑(h.toFinset.biUnion F) := by
      intro z hz
      have hz' := (he z).mp (Nat.pos_of_ne_zero hz)
      exact Finset.mem_biUnion.mpr ⟨a z, hm z hz', (a.finite_fiber _).mem_toFinset.mpr rfl⟩
    refine (finsum_eq_sum_of_support_subset m hs).trans (Finset.sum_biUnion ?_)
    intro P _ Q _ hPQ
    apply Finset.disjoint_left.mpr
    intro z hP hQ
    have hp : a z = P := (a.finite_fiber P).mem_toFinset.mp hP
    have hq : a z = Q := (a.finite_fiber Q).mem_toFinset.mp hQ
    exact hPQ (hp.symm.trans hq)

end General

open AlgebraicCurve ModularCurve Paper60.OggHecke
local notation "ℚbar" => AlgebraicClosure ℚ
variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k]
variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "act" => intermediateJacobianAutTate N Δ p k
local notation "D" => arithmeticDiamond N Δ
local notation "T" => intermediateHeckeTate N Δ p k ⟨ℓ, Fact.out⟩

variable (hg : ¬ ℓ ∣ N)
local notation "B" => act (D (primeDiamond hg)) * T

local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Ga" => (Fa ≃ₐ[ℚbar] Fa)
local notation "pt" => pointDivisor N ℓ Δ hg
local notation "mix" => fun a b : Ga =>
  mixedHeckeTrace B T (act a) (act a⁻¹) (act b) (act b⁻¹)

variable (ι : ℚbar →ₐ[ℚ] ℂ)

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- The analytic intersection of the Hecke correspondence with its translate,
computed when the intersection is proper. -/
def heckeIntersectionNumber (u v : Aut) : ℕ :=
  correspondenceIntersectionNumber (firstProjection N ℓ Δ) (secondProjection N ℓ Δ hg) u v

/-- The contribution lying above one input of the Hecke operator. -/
def heckeIntersectionMultiplicity (u v : Aut) (P : X) : ℕ :=
  correspondenceIntersectionMultiplicity (firstProjection N ℓ Δ) (secondProjection N ℓ Δ hg) u v P

theorem heckeIntersectionNumber_group (u v : Aut)
    (h : {P : X | ∃ Q, Q ∈ (pt P).support ∧ v Q ∈ (pt (u P)).support}.Finite) :
    (∀ P ∈ h.toFinset, 0 < heckeIntersectionMultiplicity N Δ ℓ hg u v P) ∧
      heckeIntersectionNumber N Δ ℓ hg u v =
        ∑ P ∈ h.toFinset, heckeIntersectionMultiplicity N Δ ℓ hg u v P := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  let : CompactSpace (Analytic.Curve (sourceGroup N ℓ Δ)) :=
    (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  exact correspondenceIntersectionNumber_group (firstProjection N ℓ Δ)
    (secondProjection N ℓ Δ hg) (u.mdifferentiable (by simp)) (v.mdifferentiable (by simp)) h

/-- The geometric trace comparison for the actual sum of local analytic orders. -/
def HeckeIntersectionTraceIdentity : Prop :=
  ∀ (u v : Aut) (a b : Ga), AnalyticAutDescends N Δ ι u a → AnalyticAutDescends N Δ ι v b →
    {P : X | ∃ Q, Q ∈ (pt P).support ∧ v Q ∈ (pt (u P)).support}.Finite →
      mix a b + 2 * (heckeIntersectionNumber N Δ ℓ hg u v : k) = 4 * ((ℓ : k) + 1)^2

theorem finiteHeckeIntersectionFormula_of_traceIdentity
    (h : HeckeIntersectionTraceIdentity N Δ p k ℓ hg ι) :
    FiniteHeckeIntersectionFormula N Δ p k ℓ hg ι := by
  intro u v a b hu hv hfin
  obtain ⟨hpos, he⟩ := heckeIntersectionNumber_group N Δ ℓ hg u v hfin
  refine ⟨heckeIntersectionMultiplicity N Δ ℓ hg u v, hpos, ?_⟩
  rw [← he]
  exact h u v a b hu hv hfin

#print axioms correspondenceIntersectionNumber_group
#print axioms heckeIntersectionNumber_group
#print axioms finiteHeckeIntersectionFormula_of_traceIdentity

end
end Paper60.OggPort
