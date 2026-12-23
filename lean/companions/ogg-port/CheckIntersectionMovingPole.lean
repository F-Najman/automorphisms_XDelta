import CheckIntersectionCauchyAnalytic
import CheckIntersectionReplace

/-! # The simple pole in the moving parameter at a frame point

Use a frame that differs at just this point. In a parameter h the
normalizing correction has leading coefficient dh/dπ times the dual
differential. Here π is the uniformizer used by evaluation at the point.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Filter IsManifold
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open P2MW.S_AlgebraicCurve_exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero.ThirdKindResidueDivisor.Place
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

variable [HasCanonicalDivisor (K := ℂ) (F := F)] {n : ℕ} (f : Frame ℂ F n)
  (hfg : ∃ x : F, Transcendental ℂ x ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
  {o w : Place ℂ F}

include hF in
/-- As the moving pole v approaches w, the coefficient at w has
principal part −(dh/dπ)(w)/h(v) in the parameter h. -/
theorem Frame.value_kernel_pole (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (hwo : w ≠ o) :
    ∃ (h : F) (R : ℂ → ℂ), w.ord h = 1 ∧ w.evalAt h = 0 ∧
      AnalyticAt ℂ R 0 ∧ R 0 = w.evalAt (h / w.dCoordFn) ∧ R 0 ≠ 0 ∧
      ∀ᶠ v in 𝓝[≠] w, -(v.evalAt h) * value w (f.kernel hfg o v) = R (v.evalAt h) := by
  classical
  obtain ⟨x,hx,hfd⟩ := id hfg
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional hx hfd
  let : ∀ v : X, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hh₀ := Frame.exists_interpolate_analytic hF f hfg ho hw hwo (∅ : Finset X) (Finset.notMem_empty w)
  obtain ⟨d,P,Q,h,j,A,s,hj,_,_,he,hz,hA,hk⟩ := hh₀
  let R (c : ℂ) := ∑ i, A i c * value w (f.kernel hfg o (P i))
  have hs (i : Fin d) : 0 ≤ w.ordDifferential (f.kernel hfg o (P i)) :=
    f.kernel_regular hfg ho (s.pole i) hwo (by rw [← hj]; exact s.disjoint j i)
  have heq : ∀ᶠ v in 𝓝 w,
      value w ((h - algebraMap ℂ F (v.evalAt h)) • f.kernel hfg o v) = R (v.evalAt h) := by
    filter_upwards [hk] with v hv
    rw [hv]
    exact (value_lincomb w Finset.univ (fun i => A i (v.evalAt h))
      (fun i => f.kernel hfg o (P i)) hs).2
  have hh := f.kernel_spec hfg ho hw
  obtain ⟨hn, hr⟩ := value_smul_of_simple_zero w s.ne_zero he (hh.1 w)
  have h₀ := heq.self_of_nhds
  rw [hz, map_zero, sub_zero, hr, hh.2.1 w] at h₀
  have hr₀ : R 0 = w.evalAt (h / w.dCoordFn) := by
    simpa [difference, Ne.symm hwo] using h₀.symm
  refine ⟨h, R, he, hz, ?_, hr₀, hr₀.symm ▸ hn, ?_⟩
  · unfold R
    exact Finset.analyticAt_fun_sum _ fun i _ => (hA i).mul analyticAt_const
  have hae : ∀ᶠ v in 𝓝 w, ∀ i, f.point i ≠ v :=
    eventually_all.mpr fun i => (eventually_ne_nhds (hw i).symm).mono fun _ hv => Ne.symm hv
  filter_upwards [heq.filter_mono nhdsWithin_le_nhds, hae.filter_mono nhdsWithin_le_nhds,
    self_mem_nhdsWithin] with v hv hv' hne
  have hreg := f.kernel_regular hfg ho hv' hwo (Ne.symm (show v ≠ w from hne))
  have hm := mem_of_ord_nonneg w (f := h) (by rw [he]; norm_num)
  have hmem := mem_of_ord_nonneg w (f := w.differentialCoeff (f.kernel hfg o v)) hreg
  rw [← hv, value, value, w.differentialCoeff_smul, w.evalAt_mul_of_mem (isRational w)
    (sub_mem hm (w.algebraMap_mem' _)) hmem, sub_eq_add_neg, ← map_neg,
    evalAt_add_of_mem w (isRational w) hm (w.algebraMap_mem' _), hz, zero_add, w.evalAt_algebraMap]


include hF in
/-- The polar coefficient of the parameterized kernel at the j-th
evaluation point is its dual basis differential in the evaluation
uniformizer. The new frame is regular at the moving point. -/
theorem Frame.moving_pole (r : Frame ℂ F (genus ℂ F)) (j : Fin (genus ℂ F))
    (hr : ∀ i, r.point i ≠ o) :
    ∃ (g : Frame ℂ F (genus ℂ F)) (h : F) (R : ℂ → ℂ),
      (∀ i, g.point i ≠ o) ∧ (∀ i, g.point i ≠ r.point j) ∧
      (r.point j).ord h = 1 ∧ (r.point j).evalAt h = 0 ∧
      AnalyticAt ℂ R 0 ∧ R 0 = value (r.point j) (D ℂ F h) ∧ R 0 ≠ 0 ∧
      ∀ᶠ v in 𝓝[≠] (r.point j), v.evalAt h • r.kernel hfg o v =
        v.evalAt h • g.kernel hfg o v + R (v.evalAt h) • (r.basis j : ΩF) := by
  classical
  let s := insert o (Finset.univ.image r.point)
  have hs (i) : r.point i ∈ s := Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  obtain ⟨f', hf'⟩ := exists_frame_avoiding hfg s
  obtain ⟨g, hg, he⟩ := r.replace f' j s hf' hs
  have hgo (i) : g.point i ≠ o := by
    by_cases hi : i = j
    · subst i
      exact fun heq => hg (heq.symm ▸ (Finset.mem_insert_self _ _))
    rw [he i hi]
    exact hr i
  have hgw (i) : g.point i ≠ r.point j := by
    by_cases hi : i = j
    · subst i
      exact fun heq => hg (heq.symm ▸ hs j)
    rw [he i hi]
    exact r.injective.ne hi
  obtain ⟨h, R, heh, hz, hR, hR₀, hn, hd⟩ :=
    Frame.value_kernel_pole hF g hfg hgo hgw (hr j)
  refine ⟨g, h, R, hgo, hgw, heh, hz, hR, ?_, hn, ?_⟩
  · exact hR₀.trans (value_D_of_simple_zero hfg heh).2.symm
  have hg' : ∀ᶠ v in 𝓝 (r.point j), ∀ i, g.point i ≠ v :=
    eventually_all.mpr fun i => (eventually_ne_nhds (hgw i).symm).mono fun _ hv => Ne.symm hv
  have hr' : ∀ᶠ v in 𝓝[≠] (r.point j), ∀ i, r.point i ≠ v := by
    refine eventually_all.mpr fun i => ?_
    by_cases hi : i = j
    · subst i
      exact (eventually_mem_nhdsWithin).mono fun v hv => Ne.symm (show v ≠ r.point j from hv)
    exact ((eventually_ne_nhds (Ne.symm (r.injective.ne hi))).mono
      fun _ hv => Ne.symm hv).filter_mono nhdsWithin_le_nhds
  filter_upwards [hd, hg'.filter_mono nhdsWithin_le_nhds, hr'] with v hv hg₀ hr₀
  rw [r.kernel_replace hfg g j he hr hr₀ hgo hg₀, smul_sub, smul_smul, ← hv,
    neg_mul, neg_smul, sub_eq_add_neg]

#print axioms Frame.moving_pole

#print axioms Frame.value_kernel_pole

end
end Paper60.OggPort.Cauchy
