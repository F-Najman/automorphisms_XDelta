import CheckIntersectionSheet
import CheckIntersectionSheetMovingPath

/-! # The expansion on an unramified sheet through a frame point -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 180000

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Filter IsManifold TauCeti TauCeti.RiemannSurface
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open scoped Manifold Topology ContDiff

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]


omit [ConnectedSpace X] in
/-- For distinct centers the incidence term is regular. An expansion on the
unique path through q therefore supplies the full sheet expansion. -/
theorem HasSheetExpansion.of_unramified_path {a b A B : FiniteHolomorphicMap Y X}
    {z q : Y} {p : ℂ → Y} {K : ℂ → Y → ℂ} {r : ℂ}
    (ha : a q = A z) (hzq : B z ≠ b q)
    (hu : ∀ᶠ u : ℂ × Y in 𝓝 (chartAt ℂ z z,q),
      a u.2 = A ((chartAt ℂ z).symm u.1) → u.2 = p u.1)
    (U : ℂ → ℂ) (hU : AnalyticAt ℂ U (chartAt ℂ z z)) (hr : U (chartAt ℂ z z) = r)
    (he : ∀ᶠ t in 𝓝[≠] (chartAt ℂ z z), (t - chartAt ℂ z z) * K t (p t) = U t) :
    HasSheetExpansion a b A B z q K r := by
  let c := chartAt ℂ z
  let w := c z
  let d := chartAt ℂ (B z)
  let u := chartAt ℂ q
  let g := incidenceCoordinate a b (A z) (B z)
  let v := fun s ↦ g (B (c.symm s))
  let l := fun s ↦ g (b (u.symm s))
  have hz : z ∈ c.source := mem_chart_source ℂ z
  have hq : q ∈ u.source := mem_chart_source ℂ q
  obtain ⟨hg,hsep⟩ := incidenceCoordinate_spec a b (A z) (B z)
  have ht := (B.holomorphic z).continuousAt.tendsto.comp (c.tendsto_symm hz)
  have hv : AnalyticAt ℂ v w := by
    have hh : AnalyticAt ℂ (fun t ↦ d (B (c.symm t))) w :=
      analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall B.holomorphic)
    exact hh.congr ((ht.eventually hsep).mono fun _ h ↦ h.1.symm)
  have hl : AnalyticAt ℂ l (u q) := by
    have hh : ∀ᶠ y in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ b) y :=
      ((b.holomorphic q).continuousAt.eventually (hg _ ⟨q,ha,rfl⟩)).mono fun y hy ↦
        hy.comp y (b.holomorphic y)
    simpa [chartAt_self_eq,Function.comp_def] using
      analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas q)
        (chart_mem_maximalAtlas (g (b q))) hq (mem_chart_source ℂ (g (b q))) hh
  have hne : v w - l (u q) ≠ 0 := by
    change g (B (c.symm (c z))) - g (b (u.symm (u q))) ≠ 0
    rw [c.left_inv hz,u.left_inv hq]
    apply sub_ne_zero.mpr
    exact fun h ↦ hzq ((hsep.self_of_nhds.2 (b q)).mp
      (h.symm.trans hsep.self_of_nhds.1)).symm
  have hJ : AnalyticAt ℂ (fun s : ℂ × ℂ ↦ deriv v s.1 / (v s.1 - l s.2)) (w,u q) :=
    (hv.deriv.comp_of_eq analyticAt_fst rfl).div
      ((hv.comp_of_eq analyticAt_fst rfl).sub (hl.comp_of_eq analyticAt_snd rfl)) hne
  refine ⟨fun s y ↦ U s - (s-w) * (deriv v s / (v s - g (b y))),?_,?_,?_⟩
  · simp only [w, c, hr, sub_self, zero_mul, sub_zero]
  · exact (hU.comp_of_eq analyticAt_fst rfl).sub ((analyticAt_fst.sub analyticAt_const).mul hJ)
  · have hh : ∀ᶠ s in 𝓝 w, s ≠ w → (s - w) * K s (p s) = U s :=
      eventually_nhdsWithin_iff.mp he
    filter_upwards [hu,(continuousAt_fst (p := (w,q))).eventually hh] with s hs he' hsw hsq
    specialize he' hsw
    rw [hs hsq,← he',mul_sub,← mul_assoc,← mul_assoc,inv_mul_cancel₀ (sub_ne_zero.mpr hsw),
      one_mul,one_mul]
    ring

variable {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [HasCanonicalDivisor (K := ℂ) (F := F)] (f : Frame ℂ F (AlgebraicCurve.genus ℂ F))
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  (e : MeromorphicFunction X ≃ₐ[ℂ] F)
  (a b A B : FiniteHolomorphicMap Y X) (o : X)

local notation "E" => analyticToNativePlaceEquiv e
local notation "V" => AlgebraicCurve.Place ℂ F

omit [HasCanonicalDivisor (K := ℂ) (F := F)] [IsCurveOver ℂ F] in
private theorem native_path_chart
    [TopologicalSpace (AlgebraicCurve.Place ℂ F)] [ChartedSpace ℂ (AlgebraicCurve.Place ℂ F)]
    (hcenter : ∀ x : X, extChartAt 𝓘(ℂ) (E x) (E x) = chartAt ℂ x x)
    (hi : ∀ (x : X) (s : ℂ), (extChartAt 𝓘(ℂ) (E x)).symm s = E ((chartAt ℂ x).symm s))
    {w : ℂ} {x : X} {r : ℂ → X}
    (hc : Tendsto r (𝓝 w) (𝓝 x)) (h : AnalyticAt ℂ (fun s ↦ chartAt ℂ x (r s)) w)
    (hr : r w = x) :
    AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) (E x) (E (r s))) w := by
  let d := chartAt ℂ x
  let u := extChartAt 𝓘(ℂ) (E x)
  have hmem : ∀ᶠ s in 𝓝 w, d (r s) ∈ u.target := by
    have he : d x = u (E x) := (hcenter x).symm
    exact h.continuousAt.eventually (by
      dsimp only; rw [hr,he]; exact extChartAt_target_mem_nhds _)
  apply h.congr
  filter_upwards [hmem,hc.eventually (d.open_source.mem_nhds (mem_chart_source ℂ x))] with s hs hs'
  have hu := u.right_inv hs
  rw [hi,d.left_inv hs'] at hu
  exact hu.symm

/-- The polar coefficient along an unramified lift is the terminal value of
the dual basis differential times the ratio of the two coordinate derivatives. -/
theorem hasSheetExpansion_moving (z q : Y) (j : Fin (AlgebraicCurve.genus ℂ F)) (p : ℂ → Y)
    (ho : ∀ i, f.point i ≠ E o) (hj : f.point j = E (b q))
    (hzo : B z ≠ o) (hzq : B z ≠ b q) (ha : a q = A z)
    (hp : p (chartAt ℂ z z) = q) (hpc : ContinuousAt p (chartAt ℂ z z))
    (hpa : AnalyticAt ℂ (fun s ↦ chartAt ℂ q (p s)) (chartAt ℂ z z))
    (hu : ∀ᶠ u : ℂ × Y in 𝓝 (chartAt ℂ z z,q),
      a u.2 = A ((chartAt ℂ z).symm u.1) → u.2 = p u.1)
    (hd : deriv (fun s ↦ (E (b (p s))).evalAt (f.point j).dCoordFn) (chartAt ℂ z z) ≠ 0) :
    let c := chartAt ℂ z
    let w := c z
    HasSheetExpansion a b A B z q (sheetCoeff f hfg e b B o c)
      (value (E (B z)) (f.basis j) *
        deriv (fun s ↦ (E (B (c.symm s))).evalAt (E (B z)).dCoordFn) w /
        deriv (fun s ↦ (E (b (p s))).evalAt (f.point j).dCoordFn) w) := by
  intro c w
  have hz : z ∈ c.source := mem_chart_source ℂ z
  have hq : q ∈ (chartAt ℂ q).source := mem_chart_source ℂ q
  have htc : w ∈ c.target := c.map_source hz
  let L := fun s ↦ B (c.symm s)
  let M := fun s ↦ b (p s)
  have hl : L w = B z := congrArg B (c.left_inv hz)
  have hm : M w = b q := congrArg b hp
  have hlc : Tendsto L (𝓝 w) (𝓝 (B z)) :=
    (B.holomorphic z).continuousAt.tendsto.comp (c.tendsto_symm hz)
  have hpc' : Tendsto p (𝓝 w) (𝓝 q) := hp ▸ hpc.tendsto
  have hmc : Tendsto M (𝓝 w) (𝓝 (b q)) := (b.holomorphic q).continuousAt.tendsto.comp hpc'
  have hla : AnalyticAt ℂ (fun s ↦ chartAt ℂ (B z) (L s)) w :=
    analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall B.holomorphic)
  have hma : AnalyticAt ℂ (fun s ↦ chartAt ℂ (b q) (M s)) w := by
    have hh : AnalyticAt ℂ (fun s ↦ chartAt ℂ (b q) (b ((chartAt ℂ q).symm s)))
        (chartAt ℂ q q) :=
      analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall b.holomorphic)
    refine (hh.comp_of_eq hpa (congrArg (chartAt ℂ q) hp)).congr ?_
    filter_upwards [hpc'.eventually ((chartAt ℂ q).open_source.mem_nhds hq)] with s hs
    rw [Function.comp_apply,(chartAt ℂ q).left_inv hs]
  obtain ⟨_,_,_,_,_,_,hF,hcenter,hi,hE⟩ := native_place_charts e
  let x := fun s ↦ E (L s)
  let v := fun s ↦ E (M s)
  have hx : x w = E (B z) := congrArg (E) hl
  have hv : v w = f.point j := (congrArg (E) hm).trans hj.symm
  have hxc : Tendsto x (𝓝 w) (𝓝 (E (B z))) := hE.continuous.continuousAt.tendsto.comp hlc
  have hvc : Tendsto v (𝓝 w) (𝓝 (f.point j)) := by
    rw [hj]
    exact hE.continuous.continuousAt.tendsto.comp hmc
  have hxa : AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) (E (B z)) (x s)) w :=
    native_path_chart e hcenter hi hlc hla hl
  have hva : AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) (f.point j) (v s)) w := by
    rw [hj]
    exact native_path_chart e hcenter hi hmc hma hm
  obtain ⟨U,hU,hr,he⟩ := Frame.moving_path hF f hfg j ho ((E).injective.ne hzo)
    (by rw [hj]; exact (E).injective.ne hzq) hxc hx hxa hvc hv hva hd
  let V₀ := fun s ↦ (x s).evalAt (E (B z)).dCoordFn
  have hV : AnalyticAt ℂ V₀ w := analyticAt_evalAt_path hF hxc hx hxa
    (mem_of_ord_nonneg _ (by rw [AlgebraicCurve.Place.ord_dCoordFn]; norm_num))
  refine HasSheetExpansion.of_unramified_path ha hzq hu (fun s ↦ U s * deriv V₀ s)
    (hU.mul hV.deriv) ?_ ?_
  · rw [hr,div_mul_eq_mul_div]
  · have hLM : ∀ᶠ s in 𝓝 w, L s ≠ M s :=
      (hlc.prodMk_nhds hmc).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hzq)
    have hreg := (hlc.eventually_ne hzo).and hLM
    filter_upwards [he,hreg.filter_mono nhdsWithin_le_nhds,
      (show ∀ᶠ s in 𝓝 w, s ∈ c.target from c.open_target.mem_nhds htc).filter_mono
        nhdsWithin_le_nhds] with s h₁ h₂ h₃
    rw [sheetCoeff_eq f hfg e b B o c (chart_mem_maximalAtlas z) h₃ (p s)
        ho h₁.1 h₂.1 h₂.2 h₁.2.1, ← mul_assoc, h₁.2.2]

#print axioms HasSheetExpansion.of_unramified_path
#print axioms hasSheetExpansion_moving

end
end Paper60.OggPort.Cauchy
