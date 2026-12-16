import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import CheckPositiveChart

/-!
For the real pairing in Proposition 4.1(b) we need change of variables
with a sum over a finite fibre. Partition the source into countably many
injectivity sets and apply the real Jacobian formula on each of them.
The argument gives integrability even if the individual summands are
unbounded near a branch value. No measurable enumeration of sheets is used.
-/

noncomputable section
open MeasureTheory Set Filter Topology
open scoped ENNReal
namespace Paper60.OggPort.Cauchy

private theorem sheet_partition {s : Set ℂ} {f d : ℂ → ℂ}
    (hs : MeasurableSet s) (hd : ∀ t ∈ s, HasStrictDerivAt f (d t) t)
    (hn : ∀ t ∈ s, d t ≠ 0) :
    ∃ S : ℕ → Set ℂ, (∀ n, MeasurableSet (S n)) ∧ Pairwise (Function.onFun Disjoint S) ∧
      (⋃ n, S n) = s ∧ ∀ n, InjOn f (S n) := by
  have h : ∀ t : ℂ, ∃ U : Set ℂ, IsOpen U ∧ InjOn f U ∧ (t ∈ s → t ∈ U) := by
    intro t
    by_cases ht : t ∈ s
    · obtain ⟨U, hu, ho, hm⟩ :=
        mem_nhds_iff.mp ((hd t ht).eventually_left_inverse (hn t ht))
      exact ⟨U, ho, LeftInvOn.injOn (f₁' := (hd t ht).localInverse _ _ _ (hn t ht))
        (fun _ hx => hu hx), fun _ => hm⟩
    · exact ⟨∅, isOpen_empty, injOn_empty _, fun h' => (ht h').elim⟩
  choose U ho hi hu using h
  obtain ⟨a, ha⟩ := (HereditarilyLindelofSpace.isLindelof s).indexed_countable_subcover
    U ho (fun t ht => mem_iUnion.mpr ⟨t, hu t ht⟩)
  let V (n : ℕ) := s ∩ U (a n)
  refine ⟨disjointed V, MeasurableSet.disjointed (f := V) (fun n =>
    hs.inter (ho (a n)).measurableSet), disjoint_disjointed V, ?_, fun n =>
    (hi _).mono ((disjointed_subset V n).trans inter_subset_right)⟩
  rw [iUnion_disjointed]
  unfold V
  rw [← inter_iUnion, inter_eq_self_of_subset_left ha]

private theorem abs_det_complex (v : ℂ) :
    |((ContinuousLinearMap.toSpanSingleton ℂ v).restrictScalars ℝ).det| = ‖v‖ ^ 2 := by
  change |LinearMap.det (LinearMap.restrictScalars ℝ
    (ContinuousLinearMap.toSpanSingleton ℂ v).toLinearMap)| = _
  rw [LinearMap.det_restrictScalars, Algebra.norm_complex_eq]
  change |Complex.normSq (ContinuousLinearMap.toSpanSingleton ℂ v).det| = _
  rw [ContinuousLinearMap.det_toSpanSingleton, Complex.normSq_eq_norm_sq, abs_of_nonneg (sq_nonneg _)]

private theorem integrate_sheet {s : Set ℂ} {f d : ℂ → ℂ} {G H : ℂ → ℝ}
    (hs : MeasurableSet s) (hd : ∀ t ∈ s, HasStrictDerivAt f (d t) t) (hi : InjOn f s)
    (hg : IntegrableOn G s) (ho : ∀ z, z ∉ f '' s → H z = 0)
    (he : ∀ t ∈ s, G t = ‖d t‖ ^ 2 * H (f t)) :
    Integrable H ∧ (∫ z, H z) = ∫ t in s, G t := by
  let D (t : ℂ) := (ContinuousLinearMap.toSpanSingleton ℂ (d t)).restrictScalars ℝ
  have hf : ∀ t ∈ s, HasFDerivWithinAt f (D t) s t := fun t ht =>
    ((hd t ht).hasDerivAt.hasFDerivAt.restrictScalars ℝ).hasFDerivWithinAt
  have hm : MeasurableSet (f '' s) := by
    have hm' := (measurableEmbedding_of_fderivWithin hs hf hi).measurableSet_image'
      (measurable_subtypeVal (MeasurableSet.univ : MeasurableSet (univ : Set ℂ)))
    rwa [image_domRestrict, univ_inter] at hm'
  have hind : (f '' s).indicator H = H :=
    indicator_eq_self.mpr fun z hz => by_contra fun h => hz (ho z h)
  have heq : EqOn G (fun t => |(D t).det| • H (f t)) s := by
    intro t ht
    simp only [D, he t ht, abs_det_complex, smul_eq_mul]
  constructor
  · rw [← hind, integrable_indicator_iff hm,
      integrableOn_image_iff_integrableOn_abs_det_fderiv_smul volume hs hf hi]
    exact hg.congr_fun heq hs
  · rw [← hind, integral_indicator hm,
      integral_image_eq_integral_abs_det_fderiv_smul volume hs hf hi]
    exact setIntegral_congr_fun hs heq.symm

private theorem sum_sheets {s : Set ℂ} {S : ℕ → Set ℂ} {G H : ℂ → ℝ} {K : ℕ → ℂ → ℝ}
    (hm : ∀ n, MeasurableSet (S n)) (hp : Pairwise (Function.onFun Disjoint S))
    (hu : (⋃ n, S n) = s) (hg : IntegrableOn G s)
    (hsum : ∀ z, HasSum (fun n => K n z) (H z)) (hk : ∀ n, Integrable (K n))
    (h : ∀ n, (∫ z, K n z) = ∫ t in S n, G t)
    (hn : ∀ n, (∫ z, ‖K n z‖) = ∫ t in S n, ‖G t‖) :
    Integrable H ∧ (∫ z, H z) = ∫ t in s, G t := by
  subst s
  have ha : ∀ i, AEStronglyMeasurable (K i) volume := fun i => (hk i).1
  have ht : (∑' i, ∫⁻ z, ‖K i z‖ₑ) ≠ ∞ := by
    have hL (i : ℕ) : (∫⁻ z, ‖K i z‖ₑ) = ∫⁻ t in S i, ‖G t‖ₑ := by
      have hi := hg.mono_set (subset_iUnion S i)
      simpa only [ofReal_integral_eq_lintegral_ofReal (hk i).norm
          (ae_of_all _ (fun z => norm_nonneg _)),
        ofReal_integral_eq_lintegral_ofReal hi.norm (ae_of_all _ (fun t => norm_nonneg _)),
        ofReal_norm] using congrArg ENNReal.ofReal (hn i)
    simp_rw [hL]
    rw [← lintegral_iUnion hm hp]
    exact hg.2.ne
  rw [show H = fun z => ∑' i, K i z from funext fun z => (hsum z).tsum_eq.symm]
  constructor
  · refine ⟨AEStronglyMeasurable.tsum ha, lt_of_le_of_lt (lintegral_mono
      (fun z => eNorm_tsum_le_tsum_eNorm (f := fun i => K i z))) ?_⟩
    rw [lintegral_tsum (fun i => (ha i).eNorm)]
    exact lt_top_iff_ne_top.mpr ht
  · rw [integral_tsum ha ht]
    simp_rw [h]
    exact (hasSum_integral_iUnion hm hp hg).tsum_eq

/-- Change variables on a finite correspondence away from its branch locus.
The points over `z` in the specified source patch have coordinates `p w`. -/
theorem integral_finite_sheets {W : Type} (b : ℂ → Finset W) (p : W → ℂ) (A : ℂ → W → ℝ)
    (s : Set ℂ) (f d : ℂ → ℂ) (G : ℂ → ℝ)
    (hs : MeasurableSet s) (hG : IntegrableOn G s)
    (hz : ∀ z, ∀ w ∈ b z, p w ∈ s ∧ f (p w) = z)
    (h1 : ∀ t ∈ s, ∃! w, w ∈ b (f t) ∧ p w = t)
    (he : ∀ z, ∀ w ∈ b z, G (p w) = ‖d (p w)‖ ^ 2 * A z w)
    (hd : ∀ t ∈ s, HasStrictDerivAt f (d t) t) (hn : ∀ t ∈ s, d t ≠ 0) :
    Integrable (fun z => ∑ w ∈ b z, A z w) ∧
      (∫ z, ∑ w ∈ b z, A z w) = ∫ t in s, G t := by
  classical
  obtain ⟨S, hm, hp, hu, hi⟩ := sheet_partition hs hd hn
  have hsub (n) : S n ⊆ s := (subset_iUnion S n).trans hu.subset
  let K (n : ℕ) (z : ℂ) := ∑ w ∈ b z, if p w ∈ S n then A z w else 0
  have hsum (z : ℂ) : HasSum (fun n => K n z) (∑ w ∈ b z, A z w) := by
    refine hasSum_sum (f := fun w n => if p w ∈ S n then A z w else 0) ?_
    intro w hw
    obtain ⟨i, hwi⟩ := mem_iUnion.mp (hu.symm.subset (hz z w hw).1)
    have heq : ∀ n, p w ∈ S n ↔ n = i := fun n =>
      ⟨fun h => by_contra fun hne => disjoint_left.mp (hp hne) h hwi, fun h => h ▸ hwi⟩
    simp_rw [heq]
    exact hasSum_ite_eq i _
  have hzero (n z) (h : z ∉ f '' S n) : K n z = 0 := by
    refine Finset.sum_eq_zero fun w hw => ite_eq_right fun hw' => ?_
    exact h ⟨p w, hw', (hz z w hw).2⟩
  have heq (n t) (ht : t ∈ S n) : G t = ‖d t‖ ^ 2 * K n (f t) := by
    obtain ⟨w, ⟨hw, hw'⟩, huniq⟩ := h1 _ (hsub n ht)
    unfold K
    rw [Finset.sum_eq_single_of_mem w hw]
    · rw [ite_eq_left (hw'.symm ▸ ht : p w ∈ S n)]
      simpa only [hw'] using he _ _ hw
    · intro u hu' hne
      refine ite_eq_right fun hu'' => hne (huniq u ⟨hu', ?_⟩)
      exact hi n hu'' ht (hz _ _ hu').2
  have piece (n) := integrate_sheet (hm n) (fun t ht => hd _ (hsub n ht)) (hi n)
    (hG.mono_set (hsub n)) (hzero n) (heq n)
  refine sum_sheets hm hp hu hG hsum (fun n => (piece n).1) (fun n => (piece n).2) ?_
  intro n
  exact (integrate_sheet (H := fun z => ‖K n z‖) (hm n) (fun t ht => hd _ (hsub n ht))
    (hi n) (hG.mono_set (hsub n)).norm (fun z hz' => by rw [hzero n z hz', norm_zero])
    (fun t ht => by rw [heq n t ht, norm_mul, Real.norm_of_nonneg (sq_nonneg _)])).2

#print axioms integral_finite_sheets

end Paper60.OggPort.Cauchy
