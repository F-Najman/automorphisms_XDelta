import CheckIntersectionCauchyCoordinate

/-! # Local analytic interpolation for the Cauchy differential

A single rational function with simple zeros and poles gives a local coordinate
at the prescribed moving point. In this coordinate the coefficients of the
finite interpolation formula are analytic functions of one scalar variable.
-/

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


variable {d n : ℕ}

private theorem analyticAt_det (M : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun c ↦ M c i j) 0) :
    AnalyticAt ℂ (fun c ↦ (M c).det) 0 := by
  simp_rw [Matrix.det_apply']
  exact Finset.analyticAt_fun_sum _ fun σ _ ↦ analyticAt_const.mul
    (Finset.analyticAt_fun_prod _ fun i _ ↦ hM (σ i) i)

theorem analyticAt_inverse_entry (M : ℂ → Matrix (Fin d) (Fin d) ℂ)
    (hM : ∀ i j, AnalyticAt ℂ (fun c ↦ M c i j) 0) (hdet : IsUnit (M 0).det)
    (i j : Fin d) : AnalyticAt ℂ (fun c ↦ (M c)⁻¹ i j) 0 := by
  simp_rw [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.smul_apply, Matrix.adjugate_apply,
    smul_eq_mul]
  refine ((analyticAt_det M hM).inv hdet.ne_zero).mul ?_
  refine analyticAt_det (fun c ↦ (M c).updateRow j (Pi.single i 1)) fun k l ↦ ?_
  by_cases hk : k = j
  · subst k
    simp only [Matrix.updateRow_self]
    exact analyticAt_const
  · simp only [Matrix.updateRow_ne hk]
    exact hM k l

include hF in
omit [IsManifold 𝓘(ℂ) ω (Place ℂ F)] in
theorem continuousAt_evalAt_of_mem (v : X) {t : F} (ht : t ∈ v.toValuationSubring) :
    ContinuousAt (fun w : X ↦ w.evalAt t) v := by
  have ha := Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF v ht
  have hc := ha.continuousAt.comp (continuousAt_extChartAt (I := 𝓘(ℂ)) v)
  apply hc.congr
  filter_upwards [(isOpen_extChartAt_source (I := 𝓘(ℂ)) v).mem_nhds
    (mem_extChartAt_source v)] with w hw
  simp only [Function.comp_apply, (extChartAt 𝓘(ℂ) v).left_inv hw]

variable [HasCanonicalDivisor (K := ℂ) (F := F)] (f : Frame ℂ F n)
  (hfg : ∃ x : F, Transcendental ℂ x ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({x} : Set F)) F)
  {h : F} {o w : Place ℂ F} {P Q : Fin d → Place ℂ F}

include hF in
/-- Simultaneous analytic interpolation along every inverse branch. -/
theorem Frame.interpolate_branches (s : SimpleFibers f o P Q h) :
    ∃ (q : Fin d → ℂ → X) (A : ℂ → Matrix (Fin d) (Fin d) ℂ),
      (∀ j, InverseBranch h (Q j) (q j)) ∧
      (∀ i j, AnalyticAt ℂ (fun c ↦ A c i j) 0) ∧
      ∀ᶠ c in 𝓝 (0 : ℂ), ∀ j,
        (h - algebraMap ℂ F c) • f.kernel hfg o (q j c) =
          ∑ i, A c i j • f.kernel hfg o (P i) := by
  obtain ⟨q,hq,hs⟩ := SimpleFibers.exists_branches hF s
  let M := fun c ↦ f.coordinateMatrix hfg o P (fun j ↦ q j c) h
  have ha (j i : Fin d) : AnalyticAt ℂ (fun c ↦ M c j i) 0 := by
    refine (hq j).eval_analytic _ ?_
    have he : (Q j).ord (h - algebraMap ℂ F 0) = 1 := by simpa using s.ord_zero j
    exact (value_diffCoeff_of_simple_zero hfg he
      (f.kernel_regular hfg s.base (s.pole i) (s.zero_ne j) (s.disjoint j i))).1
  have hd : IsUnit (M 0).det := f.coordinateMatrix_isUnit_det hfg hs.self_of_nhds
  refine ⟨q,fun c ↦ (M c)⁻¹,hq,analyticAt_inverse_entry M ha hd,?_⟩
  exact hs.mono fun c hc j ↦ f.interpolate_coordinate hfg hc j

include hF in
/-- Analytic interpolation near a moving place, with a prescribed finite
exclusion set for the two auxiliary fibers. -/
theorem Frame.exists_interpolate_analytic (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (hwo : w ≠ o) (S : Finset X) (hS : w ∉ S) :
    ∃ (d : ℕ) (P Q : Fin d → X) (h : F) (j : Fin d) (A : Fin d → ℂ → ℂ),
      SimpleFibers f o P Q h ∧ Q j = w ∧ (∀ i, P i ∉ S) ∧ (∀ i, Q i ∉ S) ∧
      w.ord h = 1 ∧ w.evalAt h = 0 ∧ (∀ i, AnalyticAt ℂ (A i) 0) ∧
      ∀ᶠ v in 𝓝 w, (h - algebraMap ℂ F (v.evalAt h)) • f.kernel hfg o v =
        ∑ i, A i (v.evalAt h) • f.kernel hfg o (P i) := by
  obtain ⟨d,P,Q,h,j,s,hj,hP,hQ⟩ := f.exists_simpleFibers_avoiding hfg ho hw hwo S hS
  have he : w.ord h = 1 := hj ▸ s.ord_zero j
  have hz : w.evalAt h = 0 := by
    have := (chartRead_simple_zero hF he).2.1
    rwa [Place.chartRead_apply,extChartAt_to_inv] at this
  obtain ⟨q,A,hq,hA,hk⟩ := Frame.interpolate_branches hF f hfg s
  refine ⟨d,P,Q,h,j,fun i c ↦ A c i j,s,hj,hP,hQ,he,hz,fun i ↦ hA i j,?_⟩
  have hc : Tendsto (fun v : X ↦ v.evalAt h) (𝓝 w) (𝓝 0) := by
    rw [← hz]
    exact continuousAt_evalAt_of_mem hF w (mem_of_ord_nonneg w (by rw [he]; norm_num))
  have hl := (hq j).left_inv
  rw [hj] at hl
  filter_upwards [hc.eventually hk,hl] with v hv hv'
  have := hv j
  rwa [hv'] at this

#print axioms analyticAt_inverse_entry
#print axioms continuousAt_evalAt_of_mem
#print axioms Frame.interpolate_branches
#print axioms Frame.exists_interpolate_analytic

end
end Paper60.OggPort.Cauchy
