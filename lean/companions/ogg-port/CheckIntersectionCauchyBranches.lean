import TauCeti.Analysis.Analytic.Order
import CheckIntersectionCauchyFibers
import Theorems.Thm_AlgebraicCurve_Place_ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead

/-! # Analytic local inverse branches of a simple fiber -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 150000

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Filter IsManifold
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open scoped Manifold Topology ContDiff

noncomputable section

variable {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]

local notation "X" => Place ℂ F
local notation "ΩF" => Ω[F⁄ℂ]

variable (hF : ∀ t : F, t ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
    meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ))


variable {h : F} {w : Place ℂ F}

include hF in
/-- Order one at a place gives a chart function with nonzero derivative. -/
theorem chartRead_simple_zero (hw : w.ord h = 1) :
    AnalyticAt ℂ (w.chartRead h) (extChartAt 𝓘(ℂ) w w) ∧
    w.chartRead h (extChartAt 𝓘(ℂ) w w) = 0 ∧
    deriv (w.chartRead h) (extChartAt 𝓘(ℂ) w w) ≠ 0 := by
  have hh : h ≠ 0 := by
    intro he
    rw [he,w.ord_zero] at hw
    exact zero_ne_one hw
  have hm := mem_of_ord_nonneg w (f := h) (by rw [hw]; norm_num)
  have ha : AnalyticAt ℂ (w.chartRead h) (extChartAt 𝓘(ℂ) w w) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w hm
  have he := (Place.ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead F hF w w
    (mem_extChartAt_source w) hm 0 (by simpa using hh)).2
  simp only [map_zero, sub_zero, hw, analyticOrderNatAt] at he
  have ho : analyticOrderAt (w.chartRead h) (extChartAt 𝓘(ℂ) w w) = 1 := by
    rw [← Nat.cast_one (R := ℕ∞), ← ENat.toNat_eq_iff one_ne_zero]
    exact_mod_cast he.symm
  have hz := ha.analyticOrderAt_ne_zero.mp (ne_zero_of_eq_one ho)
  exact ⟨ha,hz,ha.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero.mp (by simpa only [hz,sub_zero] using ho)⟩

/-- A local inverse of a rational function at a simple zero, read in the
chart where the order of every nonzero rational function agrees with its valuation. -/
structure InverseBranch (h : F) (w : X) (q : ℂ → X) : Prop where
  center : q 0 = w
  continuous : ContinuousAt q 0
  eval_analytic : ∀ t : F, t ∈ w.toValuationSubring →
    AnalyticAt ℂ (fun c ↦ (q c).evalAt t) 0
  left_inv : ∀ᶠ v in 𝓝 w, q (v.evalAt h) = v
  right_inv : ∀ᶠ c in 𝓝 (0 : ℂ), (q c).evalAt h = c
  simple : ∀ᶠ c in 𝓝 (0 : ℂ), (q c).ord (h - algebraMap ℂ F c) = 1

include hF in
theorem exists_inverseBranch (hw : w.ord h = 1) : ∃ q, InverseBranch h w q := by
  let e := extChartAt 𝓘(ℂ) w
  let g := w.chartRead h
  obtain ⟨ha,hz,hd⟩ := chartRead_simple_zero hF hw
  let r := ha.hasStrictDerivAt.localInverse _ _ _ hd
  have hr : AnalyticAt ℂ r 0 := by rw [← hz]; exact ha.analyticAt_localInverse hd
  have hl : ∀ᶠ x in 𝓝 (e w), r (g x) = x := ha.hasStrictDerivAt.eventually_left_inverse hd
  have hi : ∀ᶠ c in 𝓝 (0 : ℂ), g (r c) = c := by
    rw [← hz]
    exact ha.hasStrictDerivAt.eventually_right_inverse hd
  have h0 : r 0 = e w := by rw [← hz]; exact hl.self_of_nhds
  let q : ℂ → X := e.symm ∘ r
  have hw' : w ∈ e.source := mem_extChartAt_source w
  have hq : q 0 = w := by rw [show q 0 = e.symm (r 0) from rfl, h0, e.left_inv hw']
  have hc : ContinuousAt q 0 :=
    (show ContinuousAt e.symm (r 0) by rw [h0]; exact continuousAt_extChartAt_symm w).comp
      hr.continuousAt
  refine ⟨q,hq,hc,?_,?_,hi,?_⟩
  · intro t ht
    exact (Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w ht).comp_of_eq hr h0
  · have hs : ∀ᶠ v in 𝓝 w, v ∈ e.source := (isOpen_extChartAt_source w).mem_nhds hw'
    filter_upwards [hs,(continuousAt_extChartAt (I := 𝓘(ℂ)) w).eventually hl] with v hv hrv
    have he : g (e v) = v.evalAt h := by
      change (e.symm (e v)).evalAt h = _
      rw [e.left_inv hv]
    change e.symm (r _) = _
    rw [← he, hrv, e.left_inv hv]
  · have ht : Tendsto r (𝓝 0) (𝓝 (e w)) := h0 ▸ hr.continuousAt.tendsto
    have he := ht.eventually (extChartAt_target_mem_nhds (I := 𝓘(ℂ)) w)
    have hmem : ∀ᶠ c in 𝓝 (0 : ℂ), h ∈ (q c).toValuationSubring := by
      have hopen :=
        P2MW.S_AlgebraicCurve_Place_ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead.AlgebraicCurve.OrderDictionaryProof.isOpen_setOf_mem
          (F := F) h
      exact hc.eventually (hopen.mem_nhds (by rw [hq]; exact mem_of_ord_nonneg w (by rw [hw]; norm_num)))
    filter_upwards [hi,he,hmem,ht.eventually ha.eventually_analyticAt,
      ht.eventually (ha.deriv.continuousAt.eventually_ne hd)] with c hic hec hmc hac hdc
    have hne : h - algebraMap ℂ F c ≠ 0 := by
      intro hz'
      have h' := sub_eq_zero.mp hz'
      rw [h', w.ord_algebraMap] at hw
      exact zero_ne_one hw
    have hor := (Place.ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead F hF w (q c)
      (e.map_target hec) hmc c hne).2
    have hone := hac.analyticOrderAt_sub_eq_one_of_deriv_ne_zero hdc
    rw [show w.chartRead h (r c) = c from hic] at hone
    rw [hor, show extChartAt 𝓘(ℂ) w (q c) = r c from e.right_inv hec,
        analyticOrderNatAt, hone]
    simp

variable {d n : ℕ} {f : Frame ℂ F n} {o : Place ℂ F} {P Q : Fin d → Place ℂ F}

omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [IsCurveOver ℂ F] in
theorem SimpleFibers.translate (s : SimpleFibers f o P Q h)
    (c : ℂ) (hc' : h - algebraMap ℂ F c ≠ 0) (R : Fin d → X) (hR : ∀ i j, f.point j ≠ R i)
    (hRo : ∀ i, R i ≠ o) (hi : Function.Injective R)
    (hr : ∀ i, (R i).ord (h - algebraMap ℂ F c) = 1) :
    SimpleFibers f o P R (h - algebraMap ℂ F c) := by
  refine ⟨s.base,s.pole,hR,s.pole_ne,hRo,s.pole_inj,hi,hc',?_,hr,?_⟩
  · intro i
    by_cases hc : c = 0
    · simpa only [hc,map_zero,sub_zero] using s.ord_pole i
    rw [sub_eq_add_neg, ← map_neg,
        Place.ord_add_eq_of_lt _ s.ne_zero ((map_ne_zero _).mpr (neg_ne_zero.mpr hc))
          (by rw [s.ord_pole,Place.ord_algebraMap]; norm_num), s.ord_pole]
  · intro x hx
    exact ord_nonneg_of_mem x (sub_mem (mem_of_ord_nonneg x (s.regular x hx))
      (x.algebraMap_mem' c))

omit [IsCurveOver ℂ F] [ChartedSpace ℂ (Place ℂ F)] [IsManifold 𝓘(ℂ) ω (Place ℂ F)] in
theorem SimpleFibers.eventually_translate (s : SimpleFibers f o P Q h)
    (q : Fin d → ℂ → X) (hq : ∀ i, InverseBranch h (Q i) (q i)) :
    ∀ᶠ c in 𝓝 (0 : ℂ), SimpleFibers f o P (fun i ↦ q i c) (h - algebraMap ℂ F c) := by
  have hp : ∀ᶠ c in 𝓝 (0 : ℂ), ∀ i j, f.point j ≠ q i c := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    exact ((hq i).continuous.eventually_ne
      (by rw [(hq i).center]; exact (s.zero i j).symm)).mono fun _ he ↦ Ne.symm he
  have ho : ∀ᶠ c in 𝓝 (0 : ℂ), ∀ i, q i c ≠ o :=
    eventually_all.mpr fun i ↦ (hq i).continuous.eventually_ne
      (by rw [(hq i).center]; exact s.zero_ne i)
  have he : ∀ᶠ c in 𝓝 (0 : ℂ), ∀ i j, q i c = q j c → i = j := by
    refine eventually_all.mpr fun i ↦ eventually_all.mpr fun j ↦ ?_
    by_cases hij : i = j
    · exact .of_forall fun _ _ ↦ hij
    have hn : q i 0 ≠ q j 0 := by rw [(hq i).center,(hq j).center]; exact s.zero_inj.ne hij
    exact (((hq i).continuous.prodMk_nhds (hq j).continuous).eventually
      (isClosed_diagonal.isOpen_compl.mem_nhds hn)).mono fun _ hn' hEq ↦ False.elim (hn' hEq)
  have hr : ∀ᶠ c in 𝓝 (0 : ℂ), ∀ i, (q i c).ord (h - algebraMap ℂ F c) = 1 :=
    eventually_all.mpr fun i ↦ (hq i).simple
  have hn : ∀ᶠ c in 𝓝 (0 : ℂ), h - algebraMap ℂ F c ≠ 0 := by
    by_cases hx : ∃ t, h = algebraMap ℂ F t
    · obtain ⟨t,ht⟩ := hx
      have ht' : t ≠ 0 := fun he ↦ s.ne_zero (by rw [ht,he,map_zero])
      filter_upwards [isOpen_ne.mem_nhds ht'.symm] with c hc
      exact sub_ne_zero.mpr (by rw [ht]; exact (algebraMap ℂ F).injective.ne (Ne.symm hc))
    · exact .of_forall fun c ↦ sub_ne_zero.mpr fun he ↦ hx ⟨c,he⟩
  filter_upwards [hp,ho,he,hr,hn] with c hpc hoc hec hrc hnc
  exact s.translate c hnc _ hpc hoc (fun {i j} ↦ hec i j) hrc

include hF in
/-- Simultaneous analytic variation of every simple zero of the function.
The fixed poles do not change under translation by a scalar. -/
theorem SimpleFibers.exists_branches (s : SimpleFibers f o P Q h) :
    ∃ q : Fin d → ℂ → X, (∀ i, InverseBranch h (Q i) (q i)) ∧
      ∀ᶠ c in 𝓝 (0 : ℂ), SimpleFibers f o P (fun i ↦ q i c) (h - algebraMap ℂ F c) := by
  choose q hq using fun i ↦ exists_inverseBranch hF (s.ord_zero i)
  exact ⟨q,hq,s.eventually_translate q hq⟩

#print axioms chartRead_simple_zero
#print axioms exists_inverseBranch
#print axioms SimpleFibers.exists_branches

end
end Paper60.OggPort.Cauchy
