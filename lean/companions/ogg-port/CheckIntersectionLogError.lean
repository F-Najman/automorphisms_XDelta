import CheckIntersectionLogResidue

/-! # Holomorphic errors along moving fibres

Freeze the parameter at a point and take the first-order Taylor terms
before summing. The two fixed coefficients have holomorphic fibre sums
by the symmetric-function theorem. Strict differentiability controls
the remainder uniformly by properness, also on the branch locus.
-/

set_option autoImplicit false
set_option maxHeartbeats 650000
namespace Paper60.OggPort
open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface Asymptotics
open scoped Manifold Topology
noncomputable section

private def partialD (K : ℂ → ℂ → ℂ) (t y : ℂ) := deriv (fun s => K s y) t

private theorem partialD_germ {K : ℂ → ℂ → ℂ} {t y : ℂ}
    (h : AnalyticAt ℂ (uncurry K) (t,y)) :
    AnalyticAt ℂ (partialD K t) y ∧
      partialD K t y = fderiv ℂ (uncurry K) (t,y) (1,0) := by
  let L := ContinuousLinearMap.apply ℂ ℂ ((1,0) : ℂ × ℂ)
  have he : (fun r => fderiv ℂ (uncurry K) (t,r) (1,0)) =ᶠ[𝓝 y] partialD K t := by
    have hu : Tendsto (fun r => (t,r)) (𝓝 y) (𝓝 (t,y)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hu.eventually h.eventually_analyticAt] with r hr
    exact (hr.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,r)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const _ _))).deriv.symm
  have hc : AnalyticAt ℂ (fun r => (t,r)) y := analyticAt_const.prod analyticAt_id
  have hd : AnalyticAt ℂ (fun r => fderiv ℂ (uncurry K) (t,r)) y :=
    h.fderiv.comp_of_eq hc rfl
  refine ⟨?_, he.self_of_nhds.symm⟩
  exact ((L.analyticAt _).comp_of_eq hd rfl).congr he

private theorem parameter_error {K : ℂ → ℂ → ℂ} {t y : ℂ}
    (h : AnalyticAt ℂ (uncurry K) (t,y)) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℂ × ℂ in 𝓝 (t,y),
      ‖K p.1 p.2 - K t p.2 - (p.1-t) * partialD K t p.2‖ ≤ ε * ‖p.1-t‖ := by
  have hu : Tendsto (fun p : ℂ × ℂ => (p,(t,p.2))) (𝓝 (t,y)) (𝓝 ((t,y),(t,y))) :=
    tendsto_id.prodMk_nhds (tendsto_const_nhds.prodMk_nhds continuousAt_snd)
  obtain ⟨hd,he⟩ := partialD_germ h
  have hv : Tendsto (fun p : ℂ × ℂ => partialD K t p.2) (𝓝 (t,y)) (𝓝 (partialD K t y)) :=
    hd.continuousAt.tendsto.comp continuousAt_snd
  filter_upwards [hu.eventually (h.hasStrictFDerivAt.isLittleO.def (half_pos hε)),
    Metric.tendsto_nhds.mp hv (ε/2) (half_pos hε)] with p hp hp'
  have hsub : p - (t,p.2) = (p.1-t) • ((1,0) : ℂ × ℂ) := by ext <;> simp
  have hnorm : ‖p - (t,p.2)‖ = ‖p.1-t‖ := by simp [Prod.norm_def]
  rw [hnorm,hsub,map_smul, ← he, smul_eq_mul] at hp
  rw [dist_comm, dist_eq_norm] at hp'
  rw [show K p.1 p.2 - K t p.2 - (p.1-t) * partialD K t p.2 =
    (K p.1 p.2 - K t p.2 - (p.1-t) * partialD K t y) +
    (p.1-t) * (partialD K t y - partialD K t p.2) by ring]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul]
  exact (add_le_add hp (mul_le_mul_of_nonneg_left hp'.le (norm_nonneg _))).trans_eq (by ring)

private theorem norm_multiset_sum_bound {I : Type*} (M : Multiset I) (f : I → ℂ)
    {c : ℝ} (h : ∀ i ∈ M, ‖f i‖ ≤ c) :
    ‖(M.map f).sum‖ ≤ M.card * c := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons i M ih =>
    simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons, Nat.cast_add, Nat.cast_one]
    exact (norm_add_le _ _).trans ((add_le_add (h i (by simp))
      (ih fun j hj => h j (by simp [hj]))).trans_eq (by ring))

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]

private def InChart (K : ℂ → Y → ℂ) (t : ℂ) (q : Y) : Prop :=
  ∃ e : OpenPartialHomeomorph Y ℂ, e ∈ maximalAtlas 𝓘(ℂ) 1 Y ∧ q ∈ e.source ∧
    AnalyticAt ℂ (fun p : ℂ × ℂ => K p.1 (e.symm p.2)) (t,e q)

omit [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] in
private theorem InChart.eventually {K : ℂ → Y → ℂ} {t : ℂ} {q : Y} (h : InChart K t q) :
    ∀ᶠ p : ℂ × Y in 𝓝 (t,q), InChart K p.1 p.2 := by
  obtain ⟨e,he,hq,hk⟩ := h
  have ht : Tendsto (fun p : ℂ × Y => (p.1, e p.2)) (𝓝 (t,q)) (𝓝 (t,e q)) :=
    continuousAt_fst.tendsto.prodMk_nhds ((e.continuousAt hq).tendsto.comp continuousAt_snd)
  filter_upwards [ht.eventually hk.eventually_analyticAt,
    (continuousAt_snd (p := (t,q))).eventually (e.open_source.mem_nhds hq)] with p hp hp'
  exact ⟨e,he,hp',hp⟩

omit [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] in
private theorem InChart.coeffs {K : ℂ → Y → ℂ} {t : ℂ} {q : Y} (h : InChart K t q) :
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (K t) q ∧
    MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (fun y => deriv (fun s => K s y) t) q := by
  obtain ⟨e,he,hq,hk⟩ := h
  have aux (f : Y → ℂ) (hf : AnalyticAt ℂ (f ∘ e.symm) (e q)) :
      MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) f q := by
    simpa only [e.left_inv hq] using mdifferentiableAt_of_differentiableAt_comp_symm he
      (e.map_source hq) hf.differentiableAt
  have hh : AnalyticAt ℂ (fun r => (t,r)) (e q) := analyticAt_const.prod analyticAt_id
  exact ⟨aux _ (hk.comp_of_eq hh rfl), aux _ (partialD_germ
    (K := fun s r => K s (e.symm r)) hk).1⟩

omit [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] in
private theorem InChart.error {K : ℂ → Y → ℂ} {t : ℂ} {q : Y} (h : InChart K t q)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p : ℂ × Y in 𝓝 (t,q),
      ‖K p.1 p.2 - K t p.2 - (p.1-t) * deriv (fun s => K s p.2) t‖ ≤ ε * ‖p.1-t‖ := by
  obtain ⟨e,he,hq,hk⟩ := h
  have ht : Tendsto (fun p : ℂ × Y => (p.1, e p.2)) (𝓝 (t,q)) (𝓝 (t,e q)) :=
    continuousAt_fst.tendsto.prodMk_nhds ((e.continuousAt hq).tendsto.comp continuousAt_snd)
  filter_upwards [ht.eventually (parameter_error (K := fun s r => K s (e.symm r)) hk hε),
    (continuousAt_snd (p := (t,q))).eventually (e.open_source.mem_nhds hq)] with p hp hp'
  simpa only [partialD, e.left_inv hp'] using hp

variable [CompactSpace Y] [PreconnectedSpace X]
variable (a : FiniteHolomorphicMap Y X)

omit [IsManifold 𝓘(ℂ) 1 X] [IsManifold 𝓘(ℂ) 1 Y] [PreconnectedSpace X] [T2Space Y] in
theorem eventually_all_fibre {H : ℂ → X} {t : ℂ} (ht : ContinuousAt H t)
    {P : ℂ → Y → Prop}
    (h : ∀ q, a q = H t → ∀ᶠ p : ℂ × Y in 𝓝 (t,q), P p.1 p.2) :
    ∀ᶠ s in 𝓝 t, ∀ q, a q = H s → P s q := by
  let f := Prod.map (id : ℂ → ℂ) a
  have hc : IsClosedMap f :=
    (isProperMap_id.prodMap a.holomorphic.continuous.isProperMap).isClosedMap
  have hu : ∀ᶠ w in 𝓝 (t,H t), ∀ p ∈ f ⁻¹' {w}, P p.1 p.2 := by
    refine hc.eventually_nhds_fiber _ ?_
    rintro ⟨s,q⟩ hp
    change (s,a q) = (t,H t) at hp
    obtain ⟨rfl,hq⟩ := Prod.mk.inj hp
    exact h q hq
  filter_upwards [(tendsto_id.prodMk_nhds ht.tendsto).eventually hu] with s hs
  exact fun q hq => hs (s,q) (Prod.ext rfl hq)

omit [PreconnectedSpace X] in
private theorem analytic_frozen_fiberSum {H : ℂ → X} {t : ℂ} (ht : ContinuousAt H t)
    (hH : AnalyticAt ℂ (fun s => chartAt ℂ (H t) (H s)) t)
    {F : Y → ℂ} (hf : ∀ q, a q = H t → ∀ᶠ r in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) F r) :
    AnalyticAt ℂ (fun s => ((fiberMultiset a (H s)).map F).sum) t := by
  let d := chartAt ℂ (H t)
  have hd : H t ∈ d.source := mem_chart_source ℂ (H t)
  have h₁ := analyticAt_sum_map_fiberMultiset (e' := d) (g := F) a.holomorphic
    a.not_eventuallyConst (chart_mem_maximalAtlas (H t)) hd hf
  refine (h₁.comp_of_eq hH rfl).congr ?_
  filter_upwards [ht.eventually (d.open_source.mem_nhds hd)] with s hs
  simp only [comp_apply, d.left_inv hs, d]

private theorem diff_fiberSum {H : ℂ → X} {t : ℂ} (ht : ContinuousAt H t)
    (hH : AnalyticAt ℂ (fun s => chartAt ℂ (H t) (H s)) t)
    {K : ℂ → Y → ℂ} (hK : ∀ q, a q = H t → InChart K t q) :
    DifferentiableAt ℂ (fun s => ((fiberMultiset a (H s)).map (K s)).sum) t := by
  let D := fun q => deriv (fun s => K s q) t
  let R := fun s q => K s q - K t q - (s-t) * D q
  let T := fun (F : Y → ℂ) s => ((fiberMultiset a (H s)).map F).sum
  have hc (q) (hq : a q = H t) : ∀ᶠ r in 𝓝 q, InChart K t r :=
    (tendsto_const_nhds.prodMk_nhds tendsto_id).eventually (hK q hq).eventually
  have hk : AnalyticAt ℂ (T (K t)) t :=
    analytic_frozen_fiberSum a ht hH fun q hq => (hc q hq).mono fun _ h => h.coeffs.1
  have hd : AnalyticAt ℂ (T D) t :=
    analytic_frozen_fiberSum a ht hH fun q hq => (hc q hq).mono fun _ h => h.coeffs.2
  have hr : HasDerivAt (fun s => T (R s) s) 0 t := by
    have hz : T (R t) t = 0 := by simp [T, R]
    rw [hasDerivAt_iff_isLittleO]
    simp only [hz, smul_zero, sub_zero]
    apply isLittleO_iff.mpr
    intro ε hε
    have ha : 0 < (degree a : ℝ) := by exact_mod_cast degree_pos a
    have h₁ : ∀ᶠ s in 𝓝 t, ∀ q, a q = H s → ‖R s q‖ ≤ (ε / (degree a)) * ‖s-t‖ :=
      eventually_all_fibre a ht fun q hq => (hK q hq).error (div_pos hε ha)
    filter_upwards [h₁] with s hs
    refine (norm_multiset_sum_bound (fiberMultiset a (H s)) (R s)
      (fun q hq => hs q ((mem_fiberMultiset (a.finite_fiber _)).mp hq).1)).trans_eq ?_
    rw [a.card_fiberMultiset]
    field_simp
  have he : (fun s => ((fiberMultiset a (H s)).map (K s)).sum) =
      fun s => T (R s) s + (s-t) * T D s + T (K t) s := by
    funext s
    simp only [T, R, Multiset.sum_map_sub, Multiset.sum_map_mul_left, sub_add_cancel]
  rw [he]
  exact (hr.differentiableAt.add ((differentiableAt_id.sub_const t).mul hd.differentiableAt)).add
    hk.differentiableAt

/-- A holomorphic family summed over the moving fibre of a finite map
remains holomorphic across all branch values. The family need only be
given near the points of the central fibre. -/
theorem analyticAt_fiberSum_param (A : FiniteHolomorphicMap Z X) (z : Z)
    (K : ℂ → Y → ℂ)
    (hK : ∀ q, a q = A z → AnalyticAt ℂ
      (fun p : ℂ × ℂ => K p.1 ((chartAt ℂ q).symm p.2)) (chartAt ℂ z z, chartAt ℂ q q)) :
    AnalyticAt ℂ (fun t => ((fiberMultiset a (A ((chartAt ℂ z).symm t))).map (K t)).sum)
      (chartAt ℂ z z) := by
  let c := chartAt ℂ z
  let H := fun s => A (c.symm s)
  have hc := mem_chart_source ℂ z
  have ht : ContinuousAt H (c z) :=
    A.holomorphic.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))
  have he : ∀ᶠ s in 𝓝 (c z), ∀ q, a q = H s → InChart K s q := by
    apply eventually_all_fibre a ht
    intro q hq
    have h₀ : a q = A z := by simpa only [H,c.left_inv hc] using hq
    exact InChart.eventually ⟨chartAt ℂ q, chart_mem_maximalAtlas q,
      mem_chart_source ℂ q, hK q h₀⟩
  let S := c.target ∩ {s | ∀ q, a q = H s → InChart K s q}
  have hs : S ∈ 𝓝 (c z) := inter_mem (c.open_target.mem_nhds (c.map_source hc)) he
  refine DifferentiableOn.analyticAt (s := S) ?_ hs
  intro t ht'
  have hu := c.map_target ht'.1
  have hh : AnalyticAt ℂ (fun s => chartAt ℂ (H t) (H s)) (c (c.symm t)) :=
    analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas z) (chart_mem_maximalAtlas (H t))
      hu (mem_chart_source ℂ _) (.of_forall A.holomorphic)
  rw [c.right_inv ht'.1] at hh
  have hh' : ContinuousAt H t := A.holomorphic.continuous.continuousAt.comp
    (c.symm.continuousAt ht'.1)
  exact (diff_fiberSum a hh' hh ht'.2).differentiableWithinAt

#print axioms analyticAt_fiberSum_param
end
end Paper60.OggPort
