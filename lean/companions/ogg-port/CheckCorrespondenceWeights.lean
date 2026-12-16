import CheckHeckeCommonComponent

/-! # Multiplicities on an irreducible analytic correspondence

Work with two finite maps a,b on the same connected curve. On the source,
the number of times b(t) occurs in the fibre over a(t) takes its minimum
away from finitely many points. A support identity therefore gives equality
of weighted fibres away from finitely many inputs. Holomorphic fibre sums
then recover the equality at every input, including branch values.
-/

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace Paper60.OggPort
open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface TauCeti.AlgebraicGeometry
open GonalityBridge
open scoped Manifold Topology ContDiff

noncomputable section

private theorem sum_test_point {X : Type*} [DecidableEq X] (g : X → ℂ) (Q : X) (s : Multiset X)
    (hg : ∀ x ∈ s, g x = if Q = x then 1 else 0) : (s.map g).sum = (s.count Q : ℂ) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, Multiset.sum_cons, Multiset.count_cons,
      hg x (Multiset.mem_cons_self _ _), ih (fun y hy => hg y (Multiset.mem_cons_of_mem hy))]
    split <;> simp [add_comm]

variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y] [PreconnectedSpace Y]

omit [PreconnectedSpace X] [PreconnectedSpace Y] [CompactSpace X] in
private theorem continuousAt_fiber_sum (a : FiniteHolomorphicMap Y X) (g : Y → ℂ) (P : X)
    (hg : ∀ y ∈ a ⁻¹' {P}, ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) :
    ContinuousAt (fun x => ((fiberMultiset a x).map g).sum) P := by
  let c := chartAt ℂ P
  have hc : P ∈ c.source := mem_chart_source ℂ P
  have h := analyticAt_sum_map_fiberMultiset (e' := c) a.holomorphic a.not_eventuallyConst
    (chart_mem_maximalAtlas P) hc hg
  refine (h.continuousAt.comp (c.continuousAt hc)).congr_of_eventuallyEq ?_
  filter_upwards [c.open_source.mem_nhds hc] with x hx
  simp only [comp_apply, c.left_inv hx]


omit [PreconnectedSpace X] [PreconnectedSpace Y] in
private theorem weighted_fiber_continuation (a b : FiniteHolomorphicMap Y X)
    (u v : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X) (P : X)
    (he : ∀ᶠ x in 𝓝[≠] P, ((fiberMultiset a (u x)).map b) = (((fiberMultiset a x).map b)).map v) :
    ((fiberMultiset a (u P)).map b) = (((fiberMultiset a P).map b)).map v := by
  classical
  have : (𝓝[≠] P).NeBot := (chartAt ℂ P).nhdsNE_neBot (mem_chart_source ℂ P)
  apply Multiset.ext.mpr
  intro Q
  let s := ((fiberMultiset a (u P)).map b)
  let t := (((fiberMultiset a P).map b)).map v
  let E := (↑(s + t).toFinset : Set X)
  have hE : E.Finite := Finset.finite_toSet _
  obtain ⟨U, hU, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset
    (show (E \ {Q})ᶜ ∈ 𝓝 Q from (hE.sdiff (t := {Q})).isClosed.isOpen_compl.mem_nhds (by simp))
  let g (x : X) : ℂ := if x ∈ U then 1 else 0
  have hg (x) (hx : x ∈ E) : g x = (if Q = x then 1 else 0) ∧
      ∀ᶠ z in 𝓝 x, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g z := by
    by_cases h : Q = x
    · subst x
      have eq : g =ᶠ[𝓝 Q] fun _ => 1 :=
        .mono hU fun z hz => ite_eq_left hz
      exact ⟨by simpa using eq.self_of_nhds,
        eq.eventuallyEq_nhds.mono fun _ hz => mdifferentiableAt_const.congr_of_eventuallyEq hz⟩
    · have hnot : x ∉ U := fun hxU => hsub hxU ⟨hx, Ne.symm h⟩
      have eq : g =ᶠ[𝓝 x] fun _ => 0 :=
        .mono (hcl.isOpen_compl.mem_nhds hnot) fun z hz => ite_eq_right hz
      exact ⟨by simpa [h] using eq.self_of_nhds,
        eq.eventuallyEq_nhds.mono fun _ hz => mdifferentiableAt_const.congr_of_eventuallyEq hz⟩
  have h1 : ContinuousAt (fun x => ((((fiberMultiset a (u x)).map b)).map g).sum) P := by
    simp only [Multiset.map_map]
    refine (continuousAt_fiber_sum a (g ∘ b) (u P) ?_).comp u.continuous.continuousAt
    intro y hy
    have hmem : b y ∈ s := Multiset.mem_map.mpr
      ⟨y, (mem_fiberMultiset (a.finite_fiber _)).mpr ⟨hy, localMultiplicity_pos a y⟩, rfl⟩
    have hm : b y ∈ E := by simp [E, hmem]
    exact ((b.holomorphic y).continuousAt.eventually (hg _ hm).2).mono fun z hz =>
      hz.comp z (b.holomorphic z)
  have h2 : ContinuousAt (fun x => (((((fiberMultiset a x).map b)).map v).map g).sum) P := by
    simp only [Multiset.map_map]
    refine continuousAt_fiber_sum a (g ∘ v ∘ b) P ?_
    intro y hy
    have hmem : v (b y) ∈ t := Multiset.mem_map.mpr ⟨b y, Multiset.mem_map.mpr
      ⟨y, (mem_fiberMultiset (a.finite_fiber _)).mpr ⟨hy, localMultiplicity_pos a y⟩, rfl⟩, rfl⟩
    have hm : v (b y) ∈ E := by simp [E, hmem]
    have hv := (v.mdifferentiable (by simp)).comp b.holomorphic
    exact ((hv y).continuousAt.eventually (hg _ hm).2).mono fun z hz => hz.comp z (hv z)
  have hst : (s.map g).sum = (t.map g).sum :=
    tendsto_nhds_unique_of_eventuallyEq (h1.tendsto.mono_left nhdsWithin_le_nhds)
      (h2.tendsto.mono_left nhdsWithin_le_nhds) (he.mono fun x hx => by dsimp only; rw [hx])
  rw [sum_test_point g Q s (fun x hx => (hg x (by simp [E, hx])).1),
      sum_test_point g Q t (fun x hx => (hg x (by simp [E, hx])).1)] at hst
  exact_mod_cast hst

/-- Away from finitely many base points every occurring value has the
same multiplicity. No generic injectivity of the pair (a,b) is required. -/
theorem generic_fiber_count [DecidableEq X] (a b : FiniteHolomorphicMap Y X) :
    ∃ (m : ℕ) (E : Set X), E.Finite ∧ ∀ P ∉ E, ∀ Q ∈ (correspondencePointDivisor a b P).support,
        ((fiberMultiset a P).map b).count Q = m := by
  classical
  by_cases hn : Nonempty Y
  · let count (t : Y) := ((fiberMultiset a (a t)).map b).count (b t)
    have hex : ∃ n : ℕ, ∃ t, count t = n := ⟨_, hn.some, rfl⟩
    let m := Nat.find hex
    have hl (t : Y) : m ≤ count t := Nat.find_min' hex ⟨t, rfl⟩
    have hfin : {t : Y | m < count t}.Finite := by
      by_contra hinf
      obtain ⟨t, ht⟩ := Nat.find_spec hex
      exact (ne_of_lt (multiplicity_of_infinite a b a.holomorphic b.holomorphic m hl hinf t)) ht.symm
    refine ⟨m, _, hfin.image a, ?_⟩
    intro P hP Q hQ
    obtain ⟨t, rfl, rfl⟩ := (mem_support_correspondencePointDivisor a b _ _).mp hQ
    exact (hl t).antisymm' (le_of_not_gt fun h => hP ⟨t, h, rfl⟩)
  · refine ⟨0, ∅, finite_empty, fun P _ Q hQ => ?_⟩
    obtain ⟨t, _⟩ := (mem_support_correspondencePointDivisor a b _ _).mp hQ
    exact (hn ⟨t⟩).elim

omit [PreconnectedSpace Y] [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] in
private theorem count_zero_iff [DecidableEq X]
    (a b : FiniteHolomorphicMap Y X) (P Q : X) :
    ((fiberMultiset a P).map b).count Q = 0 ↔
      Q ∉ (correspondencePointDivisor a b P).support := by
  simp only [Multiset.count_eq_zero, Multiset.mem_map, mem_fiberMultiset (a.finite_fiber _),
    localMultiplicity_pos a, and_true, mem_support_correspondencePointDivisor]

/-- Equality of supports in a translated irreducible correspondence determines
the entire weighted fibre, even at cusps, ramification and collisions. -/
theorem weighted_fiber_of_support (a b : FiniteHolomorphicMap Y X)
    (u v : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (hs : ∀ P Q, Q ∈ (correspondencePointDivisor a b P).support ↔
      v Q ∈ (correspondencePointDivisor a b (u P)).support) (P : X) :
    (fiberMultiset a (u P)).map b = ((fiberMultiset a P).map b).map v := by
  classical
  obtain ⟨m, E, hE, h⟩ := generic_fiber_count a b
  let Z := E ∪ u ⁻¹' E
  have hZ : Z.Finite := hE.union (hE.preimage u.injective.injOn)
  apply weighted_fiber_continuation
  have havoid : ∀ᶠ x in 𝓝[≠] P, x ∉ Z := by
    have hu : (Z \ {P})ᶜ ∈ 𝓝 P := (hZ.sdiff (t := {P})).isClosed.isOpen_compl.mem_nhds (by simp)
    filter_upwards [nhdsWithin_le_nhds hu, eventually_mem_nhdsWithin] with x hx hne
    exact fun hx' => hx ⟨hx', hne⟩
  filter_upwards [havoid] with x hx
  apply Multiset.ext.mpr
  intro z
  obtain ⟨Q, hvQ⟩ : ∃ Q, v Q = z := v.surjective z
  subst z
  rw [Multiset.count_map_eq_count' v _ v.injective]
  by_cases hQ : Q ∈ (correspondencePointDivisor a b x).support
  · exact (h (u x) (fun he => hx (Or.inr he)) _ ((hs x Q).mp hQ)).trans
      (h x (fun he => hx (Or.inl he)) _ hQ).symm
  · rw [(count_zero_iff a b x Q).mpr hQ, count_zero_iff]
    exact mt (hs x Q).mpr hQ

private def pointSum {W : Type*} : Multiset W →+ WeilDivisor W where
  toFun s := (s.map WeilDivisor.ofPoint).sum
  map_zero' := by simp
  map_add' x y := by simp

private theorem pointSum_apply {W : Type*} (s : Multiset W) :
    pointSum s = (s.map WeilDivisor.ofPoint).sum := rfl

private theorem pointSum_map {V W : Type*} (f : V → W) (s : Multiset V) :
    pointSum (s.map f) = WeilDivisor.pushforward f (pointSum s) := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons x s ih =>
    rw [Multiset.map_cons, ← Multiset.singleton_add, ← Multiset.singleton_add x,
      map_add, map_add, map_add, ih]
    simp [pointSum_apply]

omit [PreconnectedSpace X] [PreconnectedSpace Y] [CompactSpace X] [CompactSpace Y]
    [T2Space X] [T2Space Y] [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] in
private theorem pointSum_fiber (a b : FiniteHolomorphicMap Y X) (P : X) :
    pointSum ((fiberMultiset a P).map b) = correspondencePointDivisor a b P := by
  rw [pointSum_map, correspondencePointDivisor, divisorPullback_ofPoint, fiberMultiset_eq_sum
    (a.finite_fiber P), map_sum, WeilDivisor.ofFinsetWithMultiplicity_eq_sum]
  simp [pointSum_apply, Multiset.map_replicate]

/-- Equality as divisors, with the local multiplicities of the first projection. -/
theorem correspondence_divisor_of_support (a b : FiniteHolomorphicMap Y X)
    (u v : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (hs : ∀ P Q, Q ∈ (correspondencePointDivisor a b P).support ↔
      v Q ∈ (correspondencePointDivisor a b (u P)).support) (P : X) :
    correspondencePointDivisor a b (u P) =
      WeilDivisor.pushforward v (correspondencePointDivisor a b P) := by
  rw [← pointSum_fiber, ← pointSum_fiber, weighted_fiber_of_support a b u v hs,
    pointSum_map v]

/-- The common-component step of Proposition 4.1(a,b). An infinite intersection
forces equality of the weighted correspondences, with no numerical hypotheses. -/
theorem correspondence_divisor_of_infinite (a b : FiniteHolomorphicMap Y X)
    (u v : X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)
    (hinf : {P | ∃ Q, Q ∈ (correspondencePointDivisor a b P).support ∧
        v Q ∈ (correspondencePointDivisor a b (u P)).support}.Infinite)
    (P : X) : correspondencePointDivisor a b (u P) =
      WeilDivisor.pushforward v (correspondencePointDivisor a b P) :=
  correspondence_divisor_of_support a b u v
    (correspondence_support_iff_of_infinite a b u v hinf) P

#print axioms generic_fiber_count
#print axioms weighted_fiber_of_support
#print axioms correspondence_divisor_of_support
#print axioms correspondence_divisor_of_infinite

end
end Paper60.OggPort
