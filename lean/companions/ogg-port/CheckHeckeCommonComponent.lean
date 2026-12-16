import CheckCorrespondenceIncidence
import CheckMarkedHeckeCriterion

/-! # From a common component to modularity

In the two trace cases of Proposition 4.1 it suffices to find infinitely
many common points. The resulting support identities already imply
modularity, independently of any comparison of intersection multiplicities.
-/

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Paper60.OggPort

open Function Set Filter TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open Paper60.GonalityBridge Paper60.Hecke
open scoped Manifold ContDiff

noncomputable section

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y] [PreconnectedSpace Y]

theorem correspondence_support_iff_of_infinite (a b : FiniteHolomorphicMap Y X)
    (u v : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (hinf : {P | ∃ Q, Q ∈ (correspondencePointDivisor a b P).support ∧
        v Q ∈ (correspondencePointDivisor a b (u P)).support}.Infinite)
    (P Q : X) : Q ∈ (correspondencePointDivisor a b P).support ↔
      v Q ∈ (correspondencePointDivisor a b (u P)).support := by
  constructor
  · exact maps_correspondence_of_infinite a b (u.mdifferentiable (by simp))
      (v.mdifferentiable (by simp)) hinf P Q
  · intro h
    have hr : {P | ∃ Q, Q ∈ (correspondencePointDivisor a b P).support ∧
        v.symm Q ∈ (correspondencePointDivisor a b (u.symm P)).support}.Infinite := by
      apply (hinf.image u.injective.injOn).mono
      rintro _ ⟨x, ⟨y, hy, hx⟩, rfl⟩
      exact ⟨v y, hx, by change v.symm (v y) ∈ (correspondencePointDivisor a b (u.symm (u x))).support; rwa [Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply]⟩
    have he := maps_correspondence_of_infinite a b (u.symm.mdifferentiable (by simp))
      (v.symm.mdifferentiable (by simp)) hr (u P) (v Q) h
    rwa [Diffeomorph.symm_apply_apply, Diffeomorph.symm_apply_apply] at he

/-- An iterated support is precisely the set reached by paths. -/
theorem mem_support_iterate_succ_iff {W : Type*} (T : WeilDivisor W →+ WeilDivisor W)
    (heff : ∀ P, 0 ≤ T (WeilDivisor.ofPoint P)) (n : ℕ) (P R : W) :
    R ∈ ((T^[n+1]) (WeilDivisor.ofPoint P)).support ↔
      ∃ Q, Q ∈ ((T^[n]) (WeilDivisor.ofPoint P)).support ∧
        R ∈ (T (WeilDivisor.ofPoint Q)).support := by
  constructor
  · intro h
    let D := (T^[n]) (WeilDivisor.ofPoint P)
    let V := {z | ∃ Q, Q ∈ D.support ∧ z ∈ (T (WeilDivisor.ofPoint Q)).support}
    let U := (Finsupp.supported ℤ ℤ V).toAddSubgroup
    have hgen : AddSubgroup.closure (WeilDivisor.ofPoint '' (D.support : Set W)) ≤ U.comap T := by
      rw [AddSubgroup.closure_le]
      rintro _ ⟨y, hy, rfl⟩
      exact (Finsupp.mem_supported (R := ℤ) _).mpr (fun z hz => ⟨y, hy, hz⟩)
    have hV : (↑(T D).support : Set W) ⊆ V :=
      (Finsupp.mem_supported (R := ℤ) _).mp
        (hgen (WeilDivisor.mem_closure_ofPoint_image_of_support_subset (Subset.rfl)))
    rw [Function.iterate_succ_apply'] at h
    exact hV h
  · rintro ⟨Q, hQ, hR⟩
    exact mem_support_iterate_add T heff hQ (n := 1) hR

variable (N ℓ : ℕ) [NeZero N] [Fact ℓ.Prime] (Δ : Subgroup (ZMod N)ˣ) (hg : ¬ ℓ ∣ N)
local notation "Γ" => gammaDelta N Δ
local notation "Aut" => Analytic.Aut Γ
local notation "C" => Analytic.Curve Γ
local notation "T" => divisorOperator N ℓ Δ hg
local notation "D" => pointDivisor N ℓ Δ hg

omit [NeZero N] in
theorem analyticAut_iterateSupport_of_support
    (hstep : ∀ u : Aut, ∃ v : Aut, ∀ P Q : C, Q ∈ (D P).support ↔ v Q ∈ (D (u P)).support)
    (u : Aut) : ∃ v : ℕ → Aut, MarkedHecke.IterateSupport N ℓ Δ hg u v := by
  choose next hnext using hstep
  have heff := fun P : C => divisorOperator_nonneg N ℓ Δ hg (WeilDivisor.ofPoint_nonneg P)
  refine ⟨fun n => (next^[n]) u, ?_⟩
  intro n
  induction n with
  | zero => intro P Q; simp [WeilDivisor.support_ofPoint]
  | succ n ih =>
    intro P Q
    rw [mem_support_iterate_succ_iff T heff, mem_support_iterate_succ_iff T heff]
    simp only [divisorOperator_ofPoint, Function.iterate_succ_apply' next]
    let w := (next^[n]) u
    constructor
    · rintro ⟨R, hR, hQ⟩
      exact ⟨w R, (ih P R).mp hR, (hnext w R Q).mp hQ⟩
    · rintro ⟨R, hR, hQ⟩
      obtain ⟨S, rfl⟩ := w.surjective R
      exact ⟨S, (ih P S).mpr hR, (hnext w S Q).mpr hQ⟩

/-- Infinitely many coincidences for every automorphism force modularity
at any good prime, including two and three. -/
theorem analyticAut_modular_of_infinite_hecke_intersection
    (hs : (-1 : (ZMod N)ˣ) ∈ Δ)
    (hinf : ∀ u : Aut, ∃ v : Aut, {P : C | ∃ Q, Q ∈ (D P).support ∧
      v Q ∈ (D (u P)).support}.Infinite) (u : Aut) : Analytic.IsModular u := by
  let : CompactSpace C := (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  let : CompactSpace (Analytic.Curve (sourceGroup N ℓ Δ)) :=
    (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient
  have hstep (w : Aut) : ∃ v : Aut, ∀ P Q : C, Q ∈ (D P).support ↔ v Q ∈ (D (w P)).support := by
    obtain ⟨v, hv⟩ := hinf w
    exact ⟨v, correspondence_support_iff_of_infinite (firstProjection N ℓ Δ)
      (secondProjection N ℓ Δ hg) w v hv⟩
  obtain ⟨v, hv⟩ := analyticAut_iterateSupport_of_support N ℓ Δ hg hstep u
  exact MarkedHecke.modular_of_iterateSupport N ℓ Δ hg hs u v hv

#print axioms correspondence_support_iff_of_infinite
#print axioms mem_support_iterate_succ_iff
#print axioms analyticAut_iterateSupport_of_support
#print axioms analyticAut_modular_of_infinite_hecke_intersection

end
end Paper60.OggPort
