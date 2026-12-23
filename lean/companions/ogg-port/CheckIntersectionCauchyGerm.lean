import CheckIntersectionCauchyValues
import TauCeti.Analysis.Analytic.MultiIndex.CoordinateDivision

/-! # The Cauchy differential near and away from the diagonal -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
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


/-- Analytic divided differences, with both variables moving. -/
theorem exists_analytic_divided_difference {A : ℂ → ℂ} (hA : AnalyticAt ℂ A 0) :
    ∃ B : ℂ × ℂ → ℂ, AnalyticAt ℂ B (0,0) ∧
      ∀ᶠ p in 𝓝 ((0,0) : ℂ × ℂ), A p.2 - A p.1 = (p.1 - p.2) * B p := by
  let g : (Fin 2 → ℂ) → ℂ := fun z ↦ A (z 0 + z 1)
  have he (i : Fin 2) : AnalyticAt ℂ (fun z : Fin 2 → ℂ ↦ z i) 0 :=
    (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin 2 ↦ ℂ) i).analyticAt _
  have hg : AnalyticAt ℂ g 0 := hA.comp_of_eq ((he 0).fun_add (he 1)) (by simp)
  obtain ⟨G,hG,hgG⟩ := hg.exists_sub_update_eventuallyEq_coord_sub_smul 0
  let φ : ℂ × ℂ → (Fin 2 → ℂ) := fun p i ↦ if i = 0 then p.1 - p.2 else p.2
  have ha : AnalyticAt ℂ φ (0,0) := by
    refine AnalyticAt.pi (f := fun i p ↦ φ p i) fun i ↦ ?_
    by_cases h : i = 0
    · simp only [φ,h,ite_true]
      exact analyticAt_fst.fun_sub analyticAt_snd
    · simp only [φ,h,ite_false]
      exact analyticAt_snd
  have hz : φ (0,0) = 0 := by ext; simp [φ]
  refine ⟨fun p ↦ -G (φ p), (hG.comp_of_eq ha hz).neg,?_⟩
  have ht : Tendsto φ (𝓝 (0,0)) (𝓝 0) := hz ▸ ha.continuousAt.tendsto
  filter_upwards [hgG.comp_tendsto ht] with p hp
  simp only [Function.comp_apply, g, φ, Pi.zero_apply, Function.update_self,
    Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0), ite_true, one_ne_zero,
    ite_false, sub_add_cancel, zero_add, sub_zero, smul_eq_mul] at hp
  rw [mul_neg, ← hp, neg_sub]

variable {n d : ℕ} {f : Frame ℂ F n} {o w x : Place ℂ F}
  {P Q : Fin d → Place ℂ F} {h t : F}

omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] in
/-- The listed zeros already have the full degree, so there are no others. -/
theorem SimpleFibers.ord_zero_off (s : SimpleFibers f o P Q h)
    (hxP : ∀ i, x ≠ P i) (hxQ : ∀ i, x ≠ Q i) : x.ord h = 0 := by
  classical
  let : HasPrincipalDivisors ℂ F := IsCurveOver.hasPrincipalDivisors
  obtain ⟨E,hE,hD⟩ := HasPrincipalDivisors.exists_divisor (K := ℂ) h s.ne_zero
  have hsubset (A : Fin d → X) (hA : ∀ i, (A i).ord h ≠ 0) : Finset.univ.image A ⊆ E.support := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    exact Finsupp.mem_support_iff.mpr (by rw [hE]; exact hA i)
  let U := Finset.univ.image P ∪ Finset.univ.image Q
  have hu : U ⊆ E.support := Finset.union_subset
    (hsubset P fun i ↦ by rw [s.ord_pole]; norm_num)
    (hsubset Q fun i ↦ by rw [s.ord_zero]; norm_num)
  have hd : Disjoint (Finset.univ.image P) (Finset.univ.image Q) := by
    rw [Finset.disjoint_left]
    intro v hv hw
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hv
    obtain ⟨j,_,hj⟩ := Finset.mem_image.mp hw
    exact s.disjoint j i hj
  rw [Divisor.degree_eq_sum_support] at hD
  simp only [IsCurveOver.deg_eq_one_of_isAlgClosed, Nat.cast_one, mul_one, hE] at hD
  have hs : ∑ v ∈ U, v.ord h = 0 := by
    unfold U
    rw [Finset.sum_union hd, Finset.sum_image s.pole_inj.injOn,
        Finset.sum_image s.zero_inj.injOn]
    simp [s.ord_pole,s.ord_zero]
  have hv : ∑ v ∈ E.support \ U, v.ord h = 0 := by
    rw [← Finset.sum_sdiff hu] at hD
    simpa [hs] using hD
  have hnn : ∀ v ∈ E.support \ U, 0 ≤ v.ord h := by
    intro v hmem
    refine s.regular v fun i he ↦ (Finset.mem_sdiff.mp hmem).2 ?_
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,he.symm⟩)
  by_contra hn
  apply hn
  refine (Finset.sum_eq_zero_iff_of_nonneg hnn).mp hv x (Finset.mem_sdiff.mpr ⟨?_,?_⟩)
  · exact Finsupp.mem_support_iff.mpr (by rw [hE]; exact hn)
  · simp [U,fun i ↦ (hxP i).symm,fun i ↦ (hxQ i).symm]

include hF in
/-- At every nearby point the same rational function is a uniformizer after
subtracting that point's value. -/
theorem eventually_simple_coordinate (hw : w.ord t = 1) :
    ∀ᶠ v in 𝓝 w, v.ord (t - algebraMap ℂ F (v.evalAt t)) = 1 := by
  obtain ⟨q,hq⟩ := exists_inverseBranch hF hw
  have h0 := hq.right_inv.self_of_nhds
  rw [hq.center] at h0
  have hc : Tendsto (fun v : X ↦ v.evalAt t) (𝓝 w) (𝓝 0) := by
    rw [← h0]
    exact continuousAt_evalAt_of_mem hF w (mem_of_ord_nonneg w (by rw [hw]; norm_num))
  filter_upwards [hq.left_inv, hc.eventually hq.simple] with v hv he
  rwa [hv] at he

omit [ChartedSpace ℂ (Place ℂ F)] [IsManifold 𝓘(ℂ) ω (Place ℂ F)] in
theorem eventually_mem_of_mem (hw : t ∈ w.toValuationSubring) :
    ∀ᶠ v in 𝓝 w, t ∈ v.toValuationSubring :=
  (P2MW.S_AlgebraicCurve_Place_ord_sub_algebraMap_eq_analyticOrderNatAt_chartRead.AlgebraicCurve.OrderDictionaryProof.isOpen_setOf_mem
    (F := F) t).mem_nhds hw

omit [ChartedSpace ℂ (Place ℂ F)] [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [IsCurveOver ℂ F] in
theorem eventually_ne_finite {ι : Type} [Finite ι] {A : ι → X} (hw : ∀ i, w ≠ A i) :
    ∀ᶠ v in 𝓝 w, ∀ i, v ≠ A i :=
  eventually_all.mpr fun i ↦ isOpen_ne.mem_nhds (hw i)

variable [HasCanonicalDivisor (K := ℂ) (F := F)] (f : Frame ℂ F n)
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)

include hF in
private theorem Frame.coeff_near (s : SimpleFibers f o P Q h)
    (hw : ∀ i, f.point i ≠ w) (hxo : x ≠ o) (hxP : ∀ i, x ≠ P i)
    (ht : x.ord t = 1) {A : Fin d → ℂ → ℂ}
    (hA : ∀ᶠ v in 𝓝 w, (h - algebraMap ℂ F (v.evalAt h)) • f.kernel hfg o v =
      ∑ i, A i (v.evalAt h) • f.kernel hfg o (P i)) :
    ∀ᶠ p in 𝓝 (x,w), p.1 ≠ p.2 →
      (p.1.evalAt h - p.2.evalAt h) * f.coeff hfg o t p.1 p.2 =
        ∑ i, A i (p.2.evalAt h) * f.coeff hfg o t p.1 (P i) := by
  have hh := eventually_mem_of_mem (mem_of_ord_nonneg x (s.regular x hxP))
  have ho : ∀ᶠ u in 𝓝 x, u ≠ o := isOpen_ne.mem_nhds hxo
  have hp := eventually_ne_finite hxP
  have hf := eventually_ne_finite (fun i ↦ (hw i).symm)
  filter_upwards [((hh.and ho).and (hp.and (eventually_simple_coordinate hF ht))).prodMk_nhds
    (hf.and hA)] with p hp hne
  exact f.interpolation_value hfg s.base (fun i ↦ (hp.2.1 i).symm) hp.1.1.2 hne
    s.pole hp.1.2.1 hp.1.2.2 hp.1.1.1 hp.2.2

include hF in
/-- Away from both poles the coefficient is holomorphic in both variables,
in any rational coordinate t of order one at x. -/
theorem Frame.analyticAt_coeff_off_diagonal (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (hwo : w ≠ o) (hxo : x ≠ o) (hxw : x ≠ w)
    (ht : x.ord t = 1) :
    let e := extChartAt 𝓘(ℂ) x
    let u := extChartAt 𝓘(ℂ) w
    AnalyticAt ℂ (fun p : ℂ × ℂ ↦ f.coeff hfg o t (e.symm p.1) (u.symm p.2))
      (e x,u w) := by
  classical
  intro e u
  obtain ⟨d,P,Q,h,j,A,s,hj,hP,hQ,hw',hz,ha,hA⟩ :=
    Frame.exists_interpolate_analytic hF f hfg ho hw hwo {x} (by simpa using hxw.symm)
  have hxP (i : Fin d) : x ≠ P i := (show P i ≠ x by simpa using hP i).symm
  have hxQ (i : Fin d) : x ≠ Q i := (show Q i ≠ x by simpa using hQ i).symm
  have he : x.ord h = 0 := s.ord_zero_off hxP hxQ
  have hx : x.evalAt h ≠ 0 :=
    x.evalAt_ne_zero_of_ord_eq_zero (isRational_of_isCurveOver x) s.ne_zero he
  have hx' : AnalyticAt ℂ (x.chartRead h) (e x) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF x (mem_of_ord_nonneg x he.ge)
  have hw'' := chartRead_simple_zero hF hw'
  have hb (i : Fin d) : AnalyticAt ℂ (fun z ↦ f.coeff hfg o t (e.symm z) (P i)) (e x) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF x
      (f.coeff_mem hfg ho (s.pole i) hxo (hxP i) ht)
  let N := fun p : ℂ × ℂ ↦ ∑ i, A i (w.chartRead h p.2) * f.coeff hfg o t (e.symm p.1) (P i)
  let H := fun p : ℂ × ℂ ↦ x.chartRead h p.1 - w.chartRead h p.2
  have hn : AnalyticAt ℂ N (e x,u w) := Finset.analyticAt_fun_sum _ fun i _ ↦
    (((ha i).comp_of_eq hw''.1 hw''.2.1).comp_of_eq analyticAt_snd rfl).mul
      ((hb i).comp_of_eq analyticAt_fst rfl)
  have hh : AnalyticAt ℂ H (e x,u w) := (hx'.comp_of_eq analyticAt_fst rfl).sub
    (hw''.1.comp_of_eq analyticAt_snd rfl)
  have hne : H (e x,u w) ≠ 0 := by
    change x.chartRead h (e x) - w.chartRead h (u w) ≠ 0
    rw [hw''.2.1, sub_zero, Place.chartRead_apply, e.left_inv (mem_extChartAt_source x)]
    exact hx
  have hp := Frame.coeff_near hF f hfg s hw hxo hxP ht hA
  have hq : ∀ᶠ p in 𝓝 (x,w), p.1 ≠ p.2 := isClosed_diagonal.isOpen_compl.mem_nhds hxw
  have htend : Tendsto (fun p : ℂ × ℂ ↦ (e.symm p.1,u.symm p.2)) (𝓝 (e x,u w)) (𝓝 (x,w)) := by
    have hg : ContinuousAt (fun p : ℂ × ℂ ↦ (e.symm p.1,u.symm p.2)) (e x,u w) :=
      ((continuousAt_extChartAt_symm (I := 𝓘(ℂ)) x).tendsto.comp (continuousAt_fst (p := (e x,u w)))).prodMk_nhds
        ((continuousAt_extChartAt_symm (I := 𝓘(ℂ)) w).tendsto.comp (continuousAt_snd (p := (e x,u w))))
    simpa only [e,u,extChartAt_to_inv] using hg.tendsto
  refine (hn.div hh hne).congr ?_
  filter_upwards [htend.eventually (hp.and hq),hh.continuousAt.eventually_ne hne] with p hv hv'
  exact (div_eq_iff hv').mpr ((hv.1 hv.2).symm.trans (mul_comm _ _))

include hF in
/-- The diagonal singular part in a single rational coordinate is the ordinary
Cauchy kernel. Its difference with the coefficient extends holomorphically
in the two chart variables. -/
theorem Frame.exists_coeff_diagonal (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (hwo : w ≠ o) :
    let e := extChartAt 𝓘(ℂ) w
    ∃ h : F, w.ord h = 1 ∧ w.evalAt h = 0 ∧
      ∃ R : ℂ × ℂ → ℂ, AnalyticAt ℂ R (e w,e w) ∧
      ∀ᶠ p in 𝓝 (w,w), p.1 ≠ p.2 → f.coeff hfg o h p.1 p.2 =
        1 / (p.1.evalAt h - p.2.evalAt h) + R (e p.1,e p.2) := by
  intro e
  obtain ⟨d,P,Q,h,j,A,s,hj,_,_,hw',hz,ha,hA⟩ :=
    Frame.exists_interpolate_analytic hF f hfg ho hw hwo ∅ (by simp)
  have hwP (i : Fin d) : w ≠ P i := hj ▸ s.disjoint j i
  obtain ⟨q,hq⟩ := exists_inverseBranch hF hw'
  have hτ := chartRead_simple_zero hF hw'
  have hc : Tendsto (fun v : X ↦ v.evalAt h) (𝓝 w) (𝓝 0) := by
    rw [← hz]
    exact continuousAt_evalAt_of_mem hF w (mem_of_ord_nonneg w (by rw [hw']; norm_num))
  have hs : ∀ᶠ v in 𝓝 w, v ∈ e.source :=
    (isOpen_extChartAt_source w).mem_nhds (mem_extChartAt_source w)
  have hdiag : ∀ᶠ v in 𝓝 w, ∑ i, A i (v.evalAt h) * f.coeff hfg o h v (P i) = 1 := by
    have hu : ∀ᶠ v in 𝓝 w, v ≠ o := isOpen_ne.mem_nhds hwo
    filter_upwards [hA,hu,eventually_ne_finite hwP,eventually_ne_finite (fun i ↦ (hw i).symm),
      eventually_simple_coordinate hF hw'] with v hv hvo hvP hvf hvt
    exact f.interpolation_diagonal hfg ho (fun i ↦ (hvf i).symm) hvo s.pole hvP hvt hv
  choose B hB hAB using fun i ↦ exists_analytic_divided_difference (ha i)
  let R : ℂ × ℂ → ℂ := fun p ↦ ∑ i, B i (w.chartRead h p.1,w.chartRead h p.2) *
    f.coeff hfg o h (e.symm p.1) (P i)
  have hα (i : Fin d) : AnalyticAt ℂ (fun z ↦ f.coeff hfg o h (e.symm z) (P i)) (e w) :=
    Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF w
      (f.coeff_mem hfg ho (s.pole i) hwo (hwP i) hw')
  have hβ : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ (w.chartRead h p.1,w.chartRead h p.2)) (e w,e w) :=
    (hτ.1.comp_of_eq analyticAt_fst rfl).prod (hτ.1.comp_of_eq analyticAt_snd rfl)
  have hr : AnalyticAt ℂ R (e w,e w) := Finset.analyticAt_fun_sum _ fun i _ ↦
    ((hB i).comp_of_eq hβ (Prod.ext hτ.2.1 hτ.2.1)).mul
      ((hα i).comp_of_eq analyticAt_fst rfl)
  refine ⟨h,hw',hz,R,hr,?_⟩
  have hp := Frame.coeff_near hF f hfg s hw hwo hwP hw' hA
  have hv : Tendsto (fun p : X × X ↦ (p.1.evalAt h,p.2.evalAt h)) (𝓝 (w,w)) (𝓝 (0,0)) :=
    (hc.comp (continuousAt_fst (p := (w,w)))).prodMk_nhds (hc.comp (continuousAt_snd (p := (w,w))))
  filter_upwards [hp, ((hs.and hq.left_inv).and hdiag).prodMk_nhds (hs.and hq.left_inv),
    hv.eventually (eventually_all.mpr hAB)] with p hp' hmem hv' hne
  obtain ⟨⟨⟨h₁,hl⟩,hd⟩,h₂,hr⟩ := hmem
  have hneq : p.1.evalAt h - p.2.evalAt h ≠ 0 := by
    apply sub_ne_zero.mpr
    intro he
    exact hne (hl.symm.trans ((congrArg q he).trans hr))
  rw [← sub_eq_iff_eq_add, eq_div_iff hneq, sub_mul, mul_comm _ (p.1.evalAt h - p.2.evalAt h),
    hp' hne]
  rw [sub_eq_iff_eq_add, ← sub_eq_iff_eq_add', ← hd, ← Finset.sum_sub_distrib]
  simp only [R, Place.chartRead_apply, show extChartAt 𝓘(ℂ) w = e from rfl, e.left_inv h₁,
    e.left_inv h₂, Finset.sum_mul]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [← sub_mul,hv' i]
    ring

#print axioms exists_analytic_divided_difference
#print axioms SimpleFibers.ord_zero_off
#print axioms eventually_simple_coordinate
#print axioms Frame.analyticAt_coeff_off_diagonal
#print axioms Frame.exists_coeff_diagonal

end
end Paper60.OggPort.Cauchy
