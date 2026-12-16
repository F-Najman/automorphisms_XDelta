import CheckIntersectionInterior
import CheckIntersectionCorrections
import TauCeti.Analysis.Complex.RiemannSurface.Ramification

/-! # Evaluation paths away from exceptional points

For both orientations of the Hecke correspondence, the same frame can
avoid a prescribed finite set at both steps. We exclude the images of
exceptional points under both the analytic and native maps, so that the
comparison gives bijections on entire fibres.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3200000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve ModularCurve Paper60.OggHecke
open Paper60.GonalityBridge Paper60.Hecke
open TauCeti TauCeti.RiemannSurface
open scoped Manifold

noncomputable section

variable (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
  (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

local notation "Γ" => gammaDelta N Δ
local notation "X" => Analytic.Curve Γ
local notation "Aut" => Analytic.Aut Γ
local notation "Y" => Analytic.Curve (sourceGroup N ℓ Δ)
local notation "a" => firstProjection N ℓ Δ
local notation "b" => secondProjection N ℓ Δ hg
local notation "Fc" => laurentBaseChange ℂ (xHFunctionField N Δ)
local notation "Lc" => laurentBaseChange ℂ (xHTopFunctionFieldC ℚ N Δ (N * ℓ))
local notation "α" => heckeAlphaHBar ℂ N Δ ℓ
local notation "β" => heckeBetaHBar ℂ N Δ ℓ
local notation "A" => firstTranslatedProjection N Δ ℓ
local notation "B" => translatedProjection N Δ ℓ
local notation "I" => complexHecke_isIntegral N Δ ℓ
local notation "g" => AlgebraicCurve.genus ℂ Fc
local notation "topPt" => AlgebraicCurve.Place ℂ Lc
local notation "basePt" => AlgebraicCurve.Place ℂ Fc
local notation "E" => analyticToNativePlaceEquiv (analyticFourierEquiv N Δ)
local notation "P" => heckeSourcePoint N Δ ℓ hg

local instance : IsCurveOver ℂ Fc := by
  obtain ⟨f, hf, _⟩ := (intermediateFourierFieldGenerators N Δ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : IsCurveOver ℂ Lc := by
  obtain ⟨f, hf, _⟩ := (heckeTopFourierFieldGenerators N Δ ℓ).2
  exact isCurveOver_of_isAlgClosed_of_transcendental f hf

local instance : HasCanonicalDivisor (K := ℂ) (F := Fc) := by
  obtain ⟨x, hx, hfd⟩ := (intermediateFourierFieldGenerators N Δ).2
  have := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  exact hasCanonicalDivisor_of_isCurveOver

local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

local instance : CompactSpace Y := by
  let : (sourceGroup N ℓ Δ).FiniteIndex := by unfold sourceGroup; infer_instance
  exact (sourceGroup N ℓ Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- An interior point away from the prescribed set, unramified for both projections. -/
structure GenericTop (t : Finset topPt) (w : topPt) : Prop where
  interior : w ∈ heckeSourceInterior N Δ ℓ
  avoid : w ∉ t
  first : localMultiplicity a (P w) = 1
  second : localMultiplicity b (P w) = 1

private theorem exists_genericTop_off (t : Finset topPt) :
    ∃ T : Finset topPt, ∀ w ∉ T, GenericTop N Δ ℓ hg t w := by
  classical
  have hr := ((a).finite_setOf_one_lt_localMultiplicity.union
    (b).finite_setOf_one_lt_localMultiplicity).preimage (P).injective.injOn
  have ht := (finite_compl_heckeSourceInterior N Δ ℓ hg).union hr
  refine ⟨t ∪ ht.toFinset, ?_⟩
  intro w hw
  obtain ⟨hwt, hwr⟩ := Finset.notMem_union.mp hw
  rw [Set.Finite.mem_toFinset] at hwr
  have h := not_or.mp hwr
  have ha : ¬ 1 < localMultiplicity a (P w) := fun h' => h.2 (.inl h')
  have hb : ¬ 1 < localMultiplicity b (P w) := fun h' => h.2 (.inr h')
  exact ⟨not_not.mp h.1, hwt, le_antisymm (le_of_not_gt ha) (localMultiplicity_pos a _),
    le_antisymm (le_of_not_gt hb) (localMultiplicity_pos b _)⟩

/-- The two native fibres and their analytic counterparts agree on the entire source. -/
structure GenericPair (t : Finset topPt) (φ ψ η : Fc →ₐ[ℂ] Lc)
    (r d c : Y → X) (x : basePt) : Prop where
  first : ∀ w ∈ Place.fiberAlong φ (I φ) x, GenericTop N Δ ℓ hg t w
  second : ∀ w ∈ Place.fiberAlong φ (I φ) x,
    ∀ z ∈ Place.fiberAlong η (I η) (Place.restrictAlong ψ (I ψ) w), GenericTop N Δ ℓ hg t z
  first_iff : ∀ w, w ∈ Place.fiberAlong φ (I φ) x ↔ r (P w) = (E).symm x
  second_iff : ∀ w ∈ Place.fiberAlong φ (I φ) x, ∀ z,
    z ∈ Place.fiberAlong η (I η) (Place.restrictAlong ψ (I ψ) w) ↔ c (P z) = d (P w)

private theorem exists_fiber_off (t : Finset topPt) (φ : Fc →ₐ[ℂ] Lc) (r : Y → X)
    (hr : ∀ w ∈ heckeSourceInterior N Δ ℓ, r (P w) = (E).symm (Place.restrictAlong φ (I φ) w)) :
    ∃ U : Finset basePt, ∀ x ∉ U,
      (∀ w ∈ Place.fiberAlong φ (I φ) x, GenericTop N Δ ℓ hg t w) ∧
      (∀ w, w ∈ Place.fiberAlong φ (I φ) x ↔ r (P w) = (E).symm x) := by
  classical
  obtain ⟨T, hT⟩ := exists_genericTop_off N Δ ℓ hg t
  refine ⟨T.image (Place.restrictAlong φ (I φ)) ∪ T.image (fun w => E (r (P w))), ?_⟩
  intro x hx
  obtain ⟨hn, hu⟩ := Finset.notMem_union.mp hx
  have h : ∀ w ∈ Place.fiberAlong φ (I φ) x, GenericTop N Δ ℓ hg t w :=
    fun w hw => hT w (fun hw' => hn (Finset.mem_image.mpr ⟨w, hw', Place.mem_fiberAlong.mp hw⟩))
  refine ⟨h, fun w => ⟨fun hw => (hr w (h w hw).interior).trans
    (congrArg (E).symm (Place.mem_fiberAlong.mp hw)), fun he => ?_⟩⟩
  have hwt : w ∉ T := fun hw => hu (Finset.mem_image.mpr ⟨w, hw, by
    change E (r (P w)) = x
    rw [he, Equiv.apply_symm_apply]⟩)
  exact Place.mem_fiberAlong.mpr ((E).symm.injective
    ((hr w (hT w hwt).interior).symm.trans he))

private theorem exists_genericPair_off (t : Finset topPt) (φ ψ η : Fc →ₐ[ℂ] Lc)
    (r d c : Y → X)
    (hr : ∀ w ∈ heckeSourceInterior N Δ ℓ, r (P w) = (E).symm (Place.restrictAlong φ (I φ) w))
    (hd : ∀ w ∈ heckeSourceInterior N Δ ℓ, d (P w) = (E).symm (Place.restrictAlong ψ (I ψ) w))
    (hc : ∀ w ∈ heckeSourceInterior N Δ ℓ, c (P w) = (E).symm (Place.restrictAlong η (I η) w)) :
    ∃ U : Finset basePt, ∀ x ∉ U, GenericPair N Δ ℓ hg t φ ψ η r d c x := by
  classical
  obtain ⟨U, hU⟩ := exists_fiber_off N Δ ℓ hg t φ r hr
  obtain ⟨V, hV⟩ := exists_fiber_off N Δ ℓ hg t η c hc
  refine ⟨U ∪ (V.biUnion (Place.fiberAlong ψ (I ψ))).image (Place.restrictAlong φ (I φ)), ?_⟩
  intro x hx
  obtain ⟨hxU, hxV⟩ := Finset.notMem_union.mp hx
  have h : ∀ w ∈ Place.fiberAlong φ (I φ) x, Place.restrictAlong ψ (I ψ) w ∉ V :=
    fun w hw hy => hxV (Finset.mem_image.mpr ⟨w, Finset.mem_biUnion.mpr
      ⟨_, hy, Place.mem_fiberAlong.mpr rfl⟩, Place.mem_fiberAlong.mp hw⟩)
  obtain ⟨h₁, h₂⟩ := hU x hxU
  refine ⟨h₁, fun w hw => (hV _ (h w hw)).1, h₂, ?_⟩
  intro w hw z
  rw [hd w (h₁ w hw).interior]
  exact (hV _ (h w hw)).2 z

/-- A common frame with matched unramified paths in both orientations. -/
structure GenericFrame (u v : Aut) (t : Finset topPt) (f : Frame ℂ Fc g) : Prop where
  good : GoodFrame N Δ ℓ u v f
  forward : ∀ i, GenericPair N Δ ℓ hg t β α (A u) b a (u ∘ a) (f.point i)
  reverse : ∀ i, GenericPair N Δ ℓ hg t α β (B v) a b (v ∘ b) (f.point i)

theorem exists_genericFrame (u v : Aut) (s : Finset basePt) (t : Finset topPt) :
    ∃ f : Frame ℂ Fc g, (∀ i, f.point i ∉ s) ∧ GenericFrame N Δ ℓ hg u v t f := by
  classical
  obtain ⟨U, hU⟩ := exists_genericPair_off N Δ ℓ hg t β α (A u) b a (u ∘ a)
    (heckeSourcePoint_second N Δ ℓ hg) (heckeSourcePoint_first N Δ ℓ hg)
    (heckeSourcePoint_firstTranslated N Δ ℓ hg u)
  obtain ⟨V, hV⟩ := exists_genericPair_off N Δ ℓ hg t α β (B v) a b (v ∘ b)
    (heckeSourcePoint_first N Δ ℓ hg) (heckeSourcePoint_second N Δ ℓ hg)
    (heckeSourcePoint_secondTranslated N Δ ℓ hg v)
  obtain ⟨f, hf, hgood⟩ := exists_goodFrame N Δ ℓ u v (s ∪ (U ∪ V))
  refine ⟨f, fun i => (Finset.notMem_union.mp (hf i)).1, hgood, ?_, ?_⟩
  · exact fun i => hU _ (Finset.notMem_union.mp (Finset.notMem_union.mp (hf i)).2).1
  · exact fun i => hV _ (Finset.notMem_union.mp (Finset.notMem_union.mp (hf i)).2).2

/-- Exclude both coordinates of every incidence, along with any further
finite exceptional sets on the base and source. -/
theorem exists_genericFrame_off_incidence (u v : Aut)
    (hfib : {x : X | ∃ y, y ∈ (pointDivisor N ℓ Δ hg x).support ∧
        v y ∈ (pointDivisor N ℓ Δ hg (u x)).support}.Finite)
    (s : Finset basePt) (t : Finset topPt) :
    ∃ (T : Finset topPt) (f : Frame ℂ Fc g), t ⊆ T ∧ (∀ i, f.point i ∉ s) ∧
      GenericFrame N Δ ℓ hg u v T f ∧
      ∀ w z : Y, a w = u (a z) → b w = v (b z) → (P).symm w ∈ T ∧ (P).symm z ∈ T := by
  classical
  have ht := ((hfib.image u).union hfib).preimage' (f := a) (fun x _ => (a).finite_fiber x)
  let T := t ∪ (ht.image (P).symm).toFinset
  obtain ⟨f, hf, he⟩ := exists_genericFrame N Δ ℓ hg u v s T
  refine ⟨T, f, Finset.subset_union_left, hf, he, ?_⟩
  intro w z hw hz
  have h : ∃ y, y ∈ (pointDivisor N ℓ Δ hg (a z)).support ∧
        v y ∈ (pointDivisor N ℓ Δ hg (u (a z))).support :=
    ⟨b z, (mem_support_correspondencePointDivisor a b _ _).mpr ⟨z, rfl, rfl⟩,
      (mem_support_correspondencePointDivisor a b _ _).mpr ⟨w, hw, hz⟩⟩
  exact ⟨Finset.mem_union.mpr (.inr ((ht.image (P).symm).mem_toFinset.mpr
      ⟨w, .inl ⟨_, h, hw.symm⟩, rfl⟩)),
    Finset.mem_union.mpr (.inr ((ht.image (P).symm).mem_toFinset.mpr ⟨z, .inr h, rfl⟩))⟩

section Comparison

variable {N Δ ℓ hg}


def GenericPair.firstEquiv {t : Finset topPt}
    {φ ψ η : Fc →ₐ[ℂ] Lc} {r d c : Y → X} {x : basePt}
    (h : GenericPair N Δ ℓ hg t φ ψ η r d c x) :
    {w // w ∈ Place.fiberAlong φ (I φ) x} ≃ {y // r y = (E).symm x} :=
  (P).subtypeEquiv h.first_iff

def GenericPair.secondEquiv {t : Finset topPt}
    {φ ψ η : Fc →ₐ[ℂ] Lc} {r d c : Y → X} {x : basePt}
    (h : GenericPair N Δ ℓ hg t φ ψ η r d c x)
    (w : topPt) (hw : w ∈ Place.fiberAlong φ (I φ) x) :
    {z // z ∈ Place.fiberAlong η (I η) (Place.restrictAlong ψ (I ψ) w)} ≃
      {y // c y = d (P w)} :=
  (P).subtypeEquiv (h.second_iff w hw)

/-- Transport both points of a path by the same equivalence of the source. -/
def GenericPair.pathEquiv {t : Finset topPt}
    {φ ψ η : Fc →ₐ[ℂ] Lc} {r d c : Y → X} {x : basePt}
    (h : GenericPair N Δ ℓ hg t φ ψ η r d c x) :
    {q : topPt × topPt // q.1 ∈ Place.fiberAlong φ (I φ) x ∧
      q.2 ∈ Place.fiberAlong η (I η) (Place.restrictAlong ψ (I ψ) q.1)} ≃
    {q : Y × Y // r q.1 = (E).symm x ∧ c q.2 = d q.1} :=
  ((P).prodCongr (P)).subtypeEquiv (fun q => by
    constructor
    · rintro ⟨hw, hz⟩
      exact ⟨(h.first_iff q.1).mp hw, (h.second_iff q.1 hw q.2).mp hz⟩
    · rintro ⟨hw, hz⟩
      have hw' := (h.first_iff q.1).mpr hw
      exact ⟨hw', (h.second_iff q.1 hw' q.2).mpr hz⟩)

@[simp] theorem GenericPair.pathEquiv_apply
    {t : Finset topPt}
    {φ ψ η : Fc →ₐ[ℂ] Lc} {r d c : Y → X} {x : basePt}
    (h : GenericPair N Δ ℓ hg t φ ψ η r d c x) (q) :
    (h.pathEquiv q).val = (P q.val.1, P q.val.2) := rfl

omit [NeZero N] [Fact (Nat.Prime ℓ)] in
private theorem localMultiplicity_aut_comp (u : Aut) (f : FiniteHolomorphicMap Y X)
    (y : Y) (hy : localMultiplicity f y = 1) :
    localMultiplicity (u ∘ f) y = 1 := by
  have hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u := u.mdifferentiable (by simp)
  have he : localMultiplicity u (f y) = 1 :=
    (localMultiplicity_eq_one_iff (.of_forall hu)).mpr
      ⟨Set.univ, Filter.univ_mem, u.injective.injOn⟩
  rw [localMultiplicity_comp_of_eventually_mdifferentiableAt (.of_forall hu)
    (.of_forall f.holomorphic), he, hy, mul_one]

theorem GenericTop.firstTranslated {t : Finset topPt} {w : topPt} (hw : GenericTop N Δ ℓ hg t w) (u : Aut) :
    localMultiplicity (u ∘ a) (P w) = 1 :=
  localMultiplicity_aut_comp u a _ hw.first

theorem GenericTop.secondTranslated {t : Finset topPt} {w : topPt} (hw : GenericTop N Δ ℓ hg t w) (v : Aut) :
    localMultiplicity (v ∘ b) (P w) = 1 :=
  localMultiplicity_aut_comp v b _ hw.second

end Comparison

#print axioms exists_genericFrame
#print axioms exists_genericFrame_off_incidence
#print axioms GenericPair.firstEquiv
#print axioms GenericPair.secondEquiv
#print axioms GenericPair.pathEquiv
#print axioms GenericTop.firstTranslated
#print axioms GenericTop.secondTranslated

end
end Paper60.OggPort.Cauchy
