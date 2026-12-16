import HeckeFibres
import CheckFiberThreshold

/-! # Irreducibility of a finite holomorphic correspondence

Test incidence against a moving point with the local characteristic polynomial
of the second projection along the fibres of the first. Its coefficients are
holomorphic even at the branch values. The identity theorem consequently
promotes infinitely many incidences on a connected compact source to all points.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Paper60.OggPort

open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface
open Paper60.GonalityBridge
open scoped Manifold Topology

noncomputable section

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y] [PreconnectedSpace Y]

omit [PreconnectedSpace X] in
/-- A local coordinate at one point, made constant near the other members of
a finite set. Near the distinguished point, equality in this coordinate detects
equality with an arbitrary point of the surface. -/
private theorem separating_coordinate (x : X) (F : Set X) (hF : F.Finite) :
    ∃ g : X → ℂ, (∀ y ∈ F, ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) ∧
      ∀ᶠ y in 𝓝 x, g y = chartAt ℂ x y ∧ ∀ t, g t = chartAt ℂ x y ↔ t = y := by
  classical
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨v, hv⟩ := exists_ne (c x)
  obtain ⟨U, hU, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (c.open_source.mem_nhds hx)
      ((hF.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)))
  let g : X → ℂ := fun t => if t ∈ U then c t else v
  have he : g =ᶠ[𝓝 x] c := by
    filter_upwards [hU] with t ht using ite_eq_left ht
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    by_cases h : y = x
    · subst y
      filter_upwards [he.eventuallyEq_nhds, c.open_source.mem_nhds hx] with t ht hc
      exact (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hc).congr_of_eventuallyEq ht
    · have hnot : y ∉ U := fun hmem => (hsub hmem).2 ⟨hy, h⟩
      have he' : g =ᶠ[𝓝 y] fun _ => v := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with t ht using ite_eq_right ht
      exact he'.eventuallyEq_nhds.mono fun t ht => mdifferentiableAt_const.congr_of_eventuallyEq ht
  · filter_upwards [hU, he, (c.continuousAt hx).eventually (isOpen_ne.mem_nhds hv.symm)] with y hy hey hne
    refine ⟨hey, fun t => ⟨?_, fun h => h.symm ▸ hey⟩⟩
    intro ht
    by_cases htU : t ∈ U
    · rw [show g t = c t from ite_eq_left htU] at ht
      exact c.injOn (hsub htU).1 (hsub hy).1 ht
    · rw [show g t = v from ite_eq_right htU] at ht
      exact (hne ht.symm).elim

private theorem count_map_separating {X : Type*} [DecidableEq X] (g : X → ℂ) (v : ℂ) (x : X)
    (hg : ∀ t, g t = v ↔ t = x) (S : Multiset X) : (S.map g).count v = S.count x := by
  induction S using Multiset.induction_on with
  | empty => simp
  | cons y S ih =>
    rw [Multiset.map_cons, Multiset.count_cons, Multiset.count_cons, ih]
    by_cases h : y = x
    · simp [h, (hg x).mpr rfl]
    · simp [Ne.symm h, Ne.symm (mt (hg y).mp h)]

omit [PreconnectedSpace Y] in
private theorem multiplicity_eventually_of_frequently [DecidableEq X]
    (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B) (z : Z)
    (m : ℕ) (hl : ∀ t, m ≤ ((fiberMultiset a (A t)).map b).count (B t))
    (h : ∃ᶠ t in 𝓝[≠] z, m < ((fiberMultiset a (A t)).map b).count (B t)) :
    ∀ᶠ t in 𝓝 z, m < ((fiberMultiset a (A t)).map b).count (B t) := by
  classical
  let c := chartAt ℂ z
  let d := chartAt ℂ (A z)
  let e := chartAt ℂ (B z)
  have hc : z ∈ c.source := mem_chart_source ℂ z
  have hd : A z ∈ d.source := mem_chart_source ℂ (A z)
  obtain ⟨g, hg, hsep⟩ := separating_coordinate (B z) _ ((a.finite_fiber (A z)).image b)
  have hbg (y) (hy : y ∈ a ⁻¹' {A z}) :
      ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ b) t :=
    ((b.holomorphic y).continuousAt.eventually (hg _ ⟨y, hy, rfl⟩)).mono fun t ht =>
      ht.comp t (b.holomorphic t)
  let R : ℂ → Multiset ℂ := fun t => (fiberMultiset a (A (c.symm t))).map (g ∘ b)
  let v : ℂ → ℂ := fun t => e (B (c.symm t))
  have hv : AnalyticAt ℂ v (c z) := analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall hB)
  have ha : AnalyticAt ℂ (fun t => d (A (c.symm t))) (c z) :=
    analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall hA)
  have hes (j : ℕ) : AnalyticAt ℂ (fun t => (R t).esymm j) (c z) := by
    have h₁ := analyticAt_esymm_map_fiberMultiset (e' := d) a.holomorphic a.not_eventuallyConst
      (chart_mem_maximalAtlas (A z)) hd hbg j
    refine (h₁.comp_of_eq ha (by rw [c.left_inv hc])).congr ?_
    have ht : Tendsto (fun t => A (c.symm t)) (𝓝 (c z)) (𝓝 (A z)) := by
      simpa only [Function.comp_def, c.left_inv hc] using
        (hA.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))).tendsto
    filter_upwards [ht.eventually (d.open_source.mem_nhds hd)] with t ht'
    simp only [comp_apply, d.left_inv ht', R]
  have hcount : ∀ᶠ t in 𝓝 (c z), (R t).count (v t) =
      ((fiberMultiset a (A (c.symm t))).map b).count (B (c.symm t)) := by
    have ht : Tendsto (fun t => B (c.symm t)) (𝓝 (c z)) (𝓝 (B z)) := by
      simpa only [Function.comp_def, c.left_inv hc] using
        (hB.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))).tendsto
    filter_upwards [ht.eventually hsep] with t ht'
    unfold R v
    rw [← Multiset.map_map]
    exact count_map_separating g _ _ ht'.2 _
  have hcard : ∀ᶠ t in 𝓝 (c z), (R t).card = degree a :=
    .of_forall fun t => by simp only [R, Multiset.card_map, a.card_fiberMultiset]
  obtain ⟨F, hF, hf⟩ := analyticAt_count_threshold hv m hcard hes (by
    filter_upwards [hcount] with t ht
    rw [ht]
    exact hl _)
  have he : ∀ᶠ t in 𝓝 z, F (c t) = 0 ↔
      m < ((fiberMultiset a (A t)).map b).count (B t) := by
    filter_upwards [c.open_source.mem_nhds hc, (c.continuousAt hc).eventually hf,
      (c.continuousAt hc).eventually hcount] with t ht ht' heq
    rw [ht', heq, c.left_inv ht]
  have ht : Tendsto c (𝓝[≠] z) (𝓝[≠] c z) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨(c.continuousAt hc).continuousWithinAt.tendsto, ?_⟩
    filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (c.open_source.mem_nhds hc)]
      with y hne hcy using fun h' => hne (Set.mem_singleton_iff.mpr (c.injOn hcy hc h'))
  have hz : F =ᶠ[𝓝 (c z)] fun _ => 0 :=
    (hF.eventually_eq_or_eventually_ne analyticAt_const).resolve_right fun hn => by
      apply h
      filter_upwards [ht.eventually hn, he.filter_mono nhdsWithin_le_nhds]
        with t hne hiff using mt hiff.mpr hne
  filter_upwards [he, (c.continuousAt hc).eventually hz] with t ht' h0 using ht'.mp h0

omit [PreconnectedSpace Y] in
/-- A fibre multiplicity that exceeds a global lower bound at infinitely
many points of a compact connected parameter curve exceeds it everywhere. -/
theorem multiplicity_of_infinite [DecidableEq X] [CompactSpace Z] [PreconnectedSpace Z]
    (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (m : ℕ) (hl : ∀ t, m ≤ ((fiberMultiset a (A t)).map b).count (B t))
    (hinf : {t | m < ((fiberMultiset a (A t)).map b).count (B t)}.Infinite) :
    ∀ t, m < ((fiberMultiset a (A t)).map b).count (B t) := by
  let P (t : Z) := m < ((fiberMultiset a (A t)).map b).count (B t)
  let U := {z | ∀ᶠ t in 𝓝 z, P t}
  have hu : IsClopen U := by
    refine ⟨isClosed_iff_frequently.mpr fun z hz => ?_, isOpen_setOfPred_eventually_nhds⟩
    by_cases h : z ∈ U
    · exact h
    · apply multiplicity_eventually_of_frequently a b hA hB z m hl
      exact frequently_nhdsWithin_iff.mpr (hz.mono fun y hy =>
        ⟨(show ∀ᶠ t in 𝓝 y, P t from hy).self_of_nhds, fun he => h (he ▸ hy)⟩)
  obtain ⟨z, _, hz⟩ := hinf.exists_accPt_of_subset_isCompact isCompact_univ (subset_univ _)
  have hzu : z ∈ U := multiplicity_eventually_of_frequently a b hA hB z m hl
    (frequently_iff_neBot.mpr hz)
  intro t
  exact (show ∀ᶠ s in 𝓝 t, P s from eq_univ_iff_forall.mp (hu.eq_univ ⟨z, hzu⟩) t).self_of_nhds

omit [PreconnectedSpace Y] in
theorem incidence_of_infinite [CompactSpace Z] [PreconnectedSpace Z]
    (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (hinf : {t | ∃ y, a y = A t ∧ b y = B t}.Infinite) :
    ∀ t, ∃ y, a y = A t ∧ b y = B t := by
  classical
  have he (t : Z) : 0 < ((fiberMultiset a (A t)).map b).count (B t) ↔
      ∃ y, a y = A t ∧ b y = B t := by
    simp only [Multiset.count_pos, Multiset.mem_map, mem_fiberMultiset (a.finite_fiber _),
      localMultiplicity_pos a, and_true]
  exact fun t => (he t).mp (multiplicity_of_infinite a b hA hB 0 (fun _ => Nat.zero_le _)
    (hinf.mono fun s hs => (he s).mpr hs) t)

/-- If the original and the translated correspondence meet over infinitely
many base points, every image pair lies on the original correspondence. -/
theorem maps_correspondence_of_infinite (a b : FiniteHolomorphicMap Y X)
    {u v : X → X} (hu : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) u) (hv : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) v)
    (hinf : {P | ∃ Q, Q ∈ (correspondencePointDivisor a b P).support ∧
        v Q ∈ (correspondencePointDivisor a b (u P)).support}.Infinite)
    (P Q : X) (hQ : Q ∈ (correspondencePointDivisor a b P).support) :
    v Q ∈ (correspondencePointDivisor a b (u P)).support := by
  let S := {t | ∃ y, a y = u (a t) ∧ b y = v (b t)}
  have hS : S.Infinite := by
    intro hfin
    apply hinf
    apply (hfin.image a).subset
    rintro x ⟨z, hx, hz⟩
    obtain ⟨t, rfl, rfl⟩ := (mem_support_correspondencePointDivisor a b x z).mp hx
    exact ⟨t, (mem_support_correspondencePointDivisor a b _ _).mp hz, rfl⟩
  obtain ⟨t, rfl, rfl⟩ := (mem_support_correspondencePointDivisor a b P Q).mp hQ
  exact (mem_support_correspondencePointDivisor a b _ _).mpr
    (incidence_of_infinite a b (hu.comp a.holomorphic) (hv.comp b.holomorphic) hS t)

#print axioms multiplicity_of_infinite
#print axioms incidence_of_infinite
#print axioms maps_correspondence_of_infinite

end
end Paper60.OggPort
