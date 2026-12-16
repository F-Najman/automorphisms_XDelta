import CheckIntersectionLog
import Mathlib.Analysis.Complex.AbsMax

/-! # Comparing logarithmic partials by one-variable slices

If two incidence equations have the same zero orders along the horizontal
slices, the difference of the corresponding logarithmic derivatives has
removable singularities on each such slice. A uniform bound on one fixed
circle and the maximum principle control the diagonal as well.
-/
set_option autoImplicit false
set_option maxHeartbeats 600000
namespace Paper60.OggPort
open Function Set Filter Metric TauCeti
open scoped Topology
noncomputable section

private theorem analyticAt_regularized {f g : ℂ → ℂ} {x : ℂ} (hg : AnalyticAt ℂ g x)
    (he : f =ᶠ[𝓝[≠] x] g) : AnalyticAt ℂ (fun t => limUnder (𝓝[≠] t) f) x := by
  refine hg.congr ?_
  have h := eventually_nhdsWithin_iff.mp he
  filter_upwards [hg.eventually_analyticAt, eventually_eventually_nhds.mpr h] with t ht hu
  symm
  have he' : f =ᶠ[𝓝[≠] t] g := by
    by_cases htx : t = x
    · exact htx.symm ▸ he
    filter_upwards [hu.filter_mono nhdsWithin_le_nhds,
      mem_nhdsWithin_of_mem_nhds (isOpen_ne.mem_nhds htx)] with y hy hy' using hy hy'
  exact (ht.continuousAt.continuousWithinAt.tendsto.congr' he'.symm).limUnder_eq

private theorem bound_diagonal {R : ℂ → ℂ → ℂ} {z : ℂ} {r : ℝ} (hr : 0 < r)
    (hrem : ∀ᶠ y in 𝓝[≠] z, ∀ x ∈ closedBall z r,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ R y =ᶠ[𝓝[≠] x] g)
    (hd : ∀ᶠ y in 𝓝[≠] z, ContinuousAt (R y) y)
    (hb : ∀ x ∈ sphere z r, ∀ᶠ p : ℂ × ℂ in 𝓝 (z, x),
      ContinuousAt (fun q : ℂ × ℂ => R q.1 q.2) p) :
    ∃ C : ℝ, ∀ᶠ t in 𝓝[≠] z, ‖R t t‖ ≤ C := by
  let G := fun p : ℂ × ℂ => R p.1 p.2
  have hc : ContinuousOn (R z) (sphere z r) := by
    intro x hx
    have hc' : ContinuousAt (fun t => (z,t)) x :=
      continuousAt_const.prodMk_nhds continuousAt_id
    exact ((hb x hx).self_of_nhds.comp (f := fun t => (z,t)) hc').continuousWithinAt
  obtain ⟨C, hC⟩ := (isCompact_sphere z r).exists_bound_of_continuousOn hc
  have hu : ∀ᶠ y in 𝓝 z, ∀ x ∈ sphere z r, ContinuousAt G (y,x) ∧ ‖R y x‖ < C + 1 := by
    apply (isCompact_sphere z r).eventually_forall_of_forall_eventually
    intro x hx
    exact (hb x hx).and ((hb x hx).self_of_nhds.norm.eventually_lt continuousAt_const
      ((hC x hx).trans_lt (lt_add_one _)))
  refine ⟨C+1, ?_⟩
  filter_upwards [hrem, hd, hu.filter_mono nhdsWithin_le_nhds,
    mem_nhdsWithin_of_mem_nhds (ball_mem_nhds z hr)] with y hy hdy huy hyr
  let H := fun x => limUnder (𝓝[≠] x) (R y)
  have han : DifferentiableOn ℂ H (closure (ball z r)) := by
    intro x hx
    obtain ⟨g, hg, he⟩ := hy x (closure_ball_subset_closedBall hx)
    exact (analyticAt_regularized hg he).differentiableAt.differentiableWithinAt
  have he (x : ℂ) (hx : ContinuousAt (R y) x) : H x = R y x :=
    (hx.tendsto.mono_left nhdsWithin_le_nhds).limUnder_eq
  rw [← he y hdy]
  refine Complex.norm_le_of_forall_mem_frontier_norm_le isBounded_ball
    han.diffContOnCl ?_ (subset_closure hyr)
  intro x hx
  obtain ⟨h₁, h₂⟩ := huy x (frontier_ball_subset_sphere hx)
  have hc' : ContinuousAt (fun t => (y,t)) x :=
    continuousAt_const.prodMk_nhds continuousAt_id
  rw [he x (h₁.comp (f := fun t => (y,t)) hc')]
  exact h₂.le

private theorem logDeriv_sub_removable {f g : ℂ → ℂ} {x : ℂ}
    (hf : AnalyticAt ℂ f x) (hg : AnalyticAt ℂ g x)
    (he : ∃ n : ℤ, meromorphicOrderAt f x = n ∧ meromorphicOrderAt g x = n) :
    ∃ h : ℂ → ℂ, AnalyticAt ℂ h x ∧
      (fun t => logDeriv f t - logDeriv g t) =ᶠ[𝓝[≠] x] h := by
  obtain ⟨n, hn, hn'⟩ := he
  obtain ⟨a, ha, ha', hfa⟩ := Contour.logDeriv_eventuallyEq_principalPart hf.meromorphicAt hn
  obtain ⟨b, hb, hb', hgb⟩ := Contour.logDeriv_eventuallyEq_principalPart hg.meromorphicAt hn'
  refine ⟨_, (ha.logDeriv ha').sub (hb.logDeriv hb'), ?_⟩
  filter_upwards [hfa, hgb] with t ht ht'
  simp only [ht, ht', add_sub_add_left_eq_sub, Pi.sub_apply]

private theorem continuousAt_logPartials {P Q : ℂ × ℂ → ℂ} {x y : ℂ}
    (hp : AnalyticAt ℂ P (x,y)) (hq : AnalyticAt ℂ Q (y,x))
    (hp₀ : P (x,y) ≠ 0) (hq₀ : Q (y,x) ≠ 0) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (y,x), ContinuousAt
      (fun q : ℂ × ℂ => logDeriv (fun t => P (t,q.1)) q.2 -
        logDeriv (fun t => Q (q.1,t)) q.2) p := by
  let G := fun p : ℂ × ℂ => fderiv ℂ P p.swap (1,0) / P p.swap -
    fderiv ℂ Q p (0,1) / Q p
  have hs : Tendsto Prod.swap (𝓝 (y,x)) (𝓝 (x,y)) := continuous_swap.continuousAt
  have he : G =ᶠ[𝓝 (y,x)] (fun q : ℂ × ℂ => logDeriv (fun t => P (t,q.1)) q.2 -
        logDeriv (fun t => Q (q.1,t)) q.2) := by
    filter_upwards [hs.eventually hp.eventually_analyticAt, hq.eventually_analyticAt] with p h₁ h₂
    have he₁ : HasDerivAt (fun t => P (t,p.1)) (fderiv ℂ P p.swap (1,0)) p.2 :=
      h₁.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,p.1)) p.2
        ((hasDerivAt_id' p.2).prodMk (hasDerivAt_const _ _))
    have he₂ : HasDerivAt (fun t => Q (p.1,t)) (fderiv ℂ Q p (0,1)) p.2 :=
      h₂.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t => (p.1,t)) p.2
        ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' p.2))
    simp only [G, logDeriv_apply, he₁.deriv, he₂.deriv]
    rfl
  filter_upwards [he.eventuallyEq_nhds, hs.eventually hp.eventually_analyticAt,
    hq.eventually_analyticAt, hs.eventually (hp.continuousAt.eventually_ne hp₀),
    hq.continuousAt.eventually_ne hq₀] with p hep h₁ h₂ hn₁ hn₂
  apply ContinuousAt.congr _ hep
  have hc (F : ℂ × ℂ → ℂ) (v q : ℂ × ℂ) (hf : AnalyticAt ℂ F q) (hne : F q ≠ 0) :
      ContinuousAt (fun t => fderiv ℂ F t v / F t) q :=
    ((ContinuousLinearMap.apply ℂ ℂ v).continuous.continuousAt.comp
      hf.fderiv.continuousAt).div hf.continuousAt hne
  exact ((hc P (1,0) p.swap h₁ hn₁).comp (f := Prod.swap)
    continuous_swap.continuousAt).sub (hc Q (0,1) p h₂ hn₂)

/-- Exchanging the equations changes the partial logarithmic derivative by a holomorphic germ if each
nearby horizontal slice has matching finite orders. The central slice
only needs isolated zeros. -/
theorem order_diagonalLogPartial_swap_nonneg {P Q : ℂ × ℂ → ℂ} {z : ℂ}
    (hp : AnalyticAt ℂ P (z,z)) (hq : AnalyticAt ℂ Q (z,z))
    (hcentral : ∀ᶠ x in 𝓝[≠] z, P (x,z) ≠ 0 ∧ Q (z,x) ≠ 0)
    (hdiag : ∀ᶠ x in 𝓝[≠] z, P (x,x) ≠ 0 ∧ Q (x,x) ≠ 0)
    (hs : ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), p.1 ≠ z →
      ∃ n : ℤ, meromorphicOrderAt (fun x => P (x,p.1)) p.2 = n ∧
        meromorphicOrderAt (fun x => Q (p.1,x)) p.2 = n) :
    0 ≤ meromorphicOrderAt (diagonalLogPartial P (1,0) - diagonalLogPartial Q (0,1)) z := by
  let R := fun y x => logDeriv (fun t => P (t,y)) x - logDeriv (fun t => Q (y,t)) x
  have ha : ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), AnalyticAt ℂ P (p.2,p.1) ∧ AnalyticAt ℂ Q p := by
    have hs' : Tendsto Prod.swap (𝓝 (z,z)) (𝓝 (z,z)) := continuous_swap.continuousAt
    exact (hs'.eventually hp.eventually_analyticAt).and hq.eventually_analyticAt
  have hc : ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), p.2 ≠ z → P (p.2,z) ≠ 0 ∧ Q (z,p.2) ≠ 0 :=
    (continuousAt_snd (p := (z,z))).eventually (eventually_nhdsWithin_iff.mp hcentral)
  obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.eventually_iff.mp (ha.and (hs.and hc))
  have hxy (x y : ℂ) (hx : x ∈ closedBall z r) (hy : y ∈ closedBall z r) :
      (y,x) ∈ closedBall (z,z) r := by
    rw [mem_closedBall, Prod.dist_eq]
    exact max_le hy hx
  have hrem : ∀ᶠ y in 𝓝[≠] z, ∀ x ∈ closedBall z r,
      ∃ g : ℂ → ℂ, AnalyticAt ℂ g x ∧ R y =ᶠ[𝓝[≠] x] g := by
    filter_upwards [eventually_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
      (closedBall_mem_nhds z hr)] with y hne hy
    intro x hx
    obtain ⟨⟨h₁,h₂⟩, h₃, _⟩ := hball (hxy x y hx hy)
    have h₄ : AnalyticAt ℂ (fun t => (t,y)) x := analyticAt_id.prod analyticAt_const
    have h₅ : AnalyticAt ℂ (fun t => (y,t)) x := analyticAt_const.prod analyticAt_id
    exact logDeriv_sub_removable (h₁.comp_of_eq h₄ rfl) (h₂.comp_of_eq h₅ rfl) (h₃ hne)
  have hd : ∀ᶠ y in 𝓝[≠] z, ContinuousAt (R y) y := by
    filter_upwards [hdiag, mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)] with y hne hy
    obtain ⟨h₁,h₂⟩ := (hball (hxy y y hy hy)).1
    exact (continuousAt_logPartials h₁ h₂ hne.1 hne.2).self_of_nhds.comp
      (f := fun t => (y,t)) (continuousAt_const.prodMk_nhds continuousAt_id)
  obtain ⟨C,hC⟩ := bound_diagonal hr hrem hd (by
    intro x hx
    obtain ⟨⟨h₁,h₂⟩, _, h₃⟩ := hball
      (hxy x z (sphere_subset_closedBall hx) (mem_closedBall_self hr.le))
    have hxz : x ≠ z := by
      intro he
      simp [he] at hx
      exact hr.ne hx
    exact continuousAt_logPartials h₁ h₂ (h₃ hxz).1 (h₃ hxz).2)
  by_contra! h
  have ht := tendsto_norm_atTop_iff_cobounded.mpr (tendsto_cobounded_of_meromorphicOrderAt_neg h)
  obtain ⟨x, h₀, hx, hx'⟩ := ((ht.eventually (eventually_gt_atTop C)).and
    (hC.and (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z hr)))).exists
  obtain ⟨h₁,h₂⟩ := (hball (hxy x x hx' hx')).1
  have he₁ : HasDerivAt (fun t => P (t,x)) (fderiv ℂ P (x,x) (1,0)) x :=
    h₁.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t => (t,x)) x
      ((hasDerivAt_id' x).prodMk (hasDerivAt_const _ _))
  have he₂ : HasDerivAt (fun t => Q (x,t)) (fderiv ℂ Q (x,x) (0,1)) x :=
    h₂.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun t => (x,t)) x
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id' x))
  simp only [R, logDeriv_apply, he₁.deriv, he₂.deriv] at hx
  exact (not_lt_of_ge hx) h₀

theorem residue_diagonalLogPartial_swap {P Q : ℂ × ℂ → ℂ} {z : ℂ}
    (hp : AnalyticAt ℂ P (z,z)) (hq : AnalyticAt ℂ Q (z,z))
    (hcentral : ∀ᶠ x in 𝓝[≠] z, P (x,z) ≠ 0 ∧ Q (z,x) ≠ 0)
    (hdiag : ∀ᶠ x in 𝓝[≠] z, P (x,x) ≠ 0 ∧ Q (x,x) ≠ 0)
    (hs : ∀ᶠ p : ℂ × ℂ in 𝓝 (z,z), p.1 ≠ z →
      ∃ n : ℤ, meromorphicOrderAt (fun x => P (x,p.1)) p.2 = n ∧
        meromorphicOrderAt (fun x => Q (p.1,x)) p.2 = n) :
    Contour.residue (diagonalLogPartial P (1,0)) z =
      Contour.residue (diagonalLogPartial Q (0,1)) z := by
  rw [← sub_eq_zero, ← Contour.residue_sub (diagonalLogPartial_meromorphicAt hp _)
    (diagonalLogPartial_meromorphicAt hq _)]
  apply Contour.residue_eq_zero_of_meromorphicOrderAt_nonneg
  exact order_diagonalLogPartial_swap_nonneg hp hq hcentral hdiag hs

#print axioms order_diagonalLogPartial_swap_nonneg
#print axioms residue_diagonalLogPartial_swap
end
end Paper60.OggPort
