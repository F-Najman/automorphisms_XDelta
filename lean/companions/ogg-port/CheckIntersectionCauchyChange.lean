import CheckIntersectionCauchyGerm
import CheckIntersectionLogCoordinate
import Theorems.Thm_AlgebraicCurve_Place_readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv

/-! # The diagonal singularity in an arbitrary local coordinate -/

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


section General
variable (hfg : ∃ t : F, Transcendental ℂ t ∧
  FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  {w x : Place ℂ F} {h t : F}

include hfg in
omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] in
theorem value_D_coord {c : ℂ} (ht : x.ord (t - algebraMap ℂ F c) = 1) :
    x.ordDifferential (D ℂ F t) = 0 ∧ value x (D ℂ F t) ≠ 0 ∧
    ∀ η : ΩF, 0 ≤ x.ordDifferential η →
      value x η = value x (D ℂ F t) * x.evalAt (Place.diffCoeff t η) := by
  obtain ⟨hne,hD⟩ := value_D_of_simple_zero hfg ht
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at hD
  refine ⟨?_,hD.symm ▸ hne,fun η hη ↦ ?_⟩
  · obtain ⟨z,hz,hfd⟩ := hfg
    let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
    have ho := Place.ordDiff_D_eq_ord_sub_one z x (ne_zero_of_eq_one ht)
    rwa [map_sub, Derivation.map_algebraMap, sub_zero, x.ordDiff_eq_ordDifferential,
      ht, sub_self] at ho
  · rw [hD]
    exact (value_diffCoeff_of_simple_zero hfg ht hη).2

include hF hfg in
/-- The analytic derivative in the chart and the value of the algebraic
differential have the same transformation law near a simple zero. -/
theorem eventually_deriv_chartRead_mul_value (hh : w.ord h = 1) (ht : w.ord t = 1) :
    ∀ᶠ x in 𝓝 w, deriv (w.chartRead h) (extChartAt 𝓘(ℂ) w x) * value x (D ℂ F t) =
      deriv (w.chartRead t) (extChartAt 𝓘(ℂ) w x) * value x (D ℂ F h) := by
  have hf := hfg
  obtain ⟨z,hz,hfd⟩ := hf
  let : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({z} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  let a := Place.diffCoeff t (D ℂ F h)
  have he : a • D ℂ F t = D ℂ F h :=
    Place.diffCoeff_smul_D_of_ord_ne_zero z w (ne_zero_of_eq_one ht) _
  have hm := mem_of_ord_nonneg w (f := h) (by rw [hh]; norm_num)
  have hn := mem_of_ord_nonneg w (f := t) (by rw [ht]; norm_num)
  have ho := (value_D_coord hfg (show w.ord (h - algebraMap ℂ F 0) = 1 by simpa using hh)).1
  have ha : a ∈ w.toValuationSubring := (value_diffCoeff_of_simple_zero hfg
    (show w.ord (t - algebraMap ℂ F 0) = 1 by simpa using ht) ho.ge).1
  have h₁ := (Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv F hfg hF w hm 1).2
    (one_mem _)
  have h₂ := (Place.readDifferential_smul_D_eventuallyEq_chartRead_mul_deriv F hfg hF w hn a).2 ha
  have hs : ∀ᶠ x in 𝓝 w, x ∈ (extChartAt 𝓘(ℂ) w).source :=
    (isOpen_extChartAt_source w).mem_nhds (mem_extChartAt_source w)
  filter_upwards [hs,(continuousAt_extChartAt w).eventually h₁,
    (continuousAt_extChartAt w).eventually h₂,eventually_simple_coordinate hF hh,
    eventually_simple_coordinate hF ht] with x hx h₁' h₂' hh' ht'
  rw [he,Place.chartRead_apply,(extChartAt 𝓘(ℂ) w).left_inv hx] at h₂'
  rw [one_smul,Place.chartRead_apply,Place.evalAt_one,one_mul,h₂'] at h₁'
  have hv := (value_D_coord hfg ht').2.2 _ (value_D_coord hfg hh').1.ge
  rw [← h₁',hv]
  unfold a
  ring

include hF hfg in
/-- Coefficients in different rational coordinates give the same analytic
differential. The neighborhood is independent of the regular differential. -/
theorem eventually_coeff_mul_deriv (hh : w.ord h = 1) (ht : w.ord t = 1) :
    ∀ᶠ x in 𝓝 w, ∀ η : ΩF, 0 ≤ x.ordDifferential η →
      x.evalAt (Place.diffCoeff h η) * deriv (w.chartRead h) (extChartAt 𝓘(ℂ) w x) =
      x.evalAt (Place.diffCoeff t η) * deriv (w.chartRead t) (extChartAt 𝓘(ℂ) w x) := by
  filter_upwards [eventually_deriv_chartRead_mul_value hF hfg hh ht,
    eventually_simple_coordinate hF hh, eventually_simple_coordinate hF ht] with x he hh' ht' η hη
  obtain ⟨_,hh₀,hh₁⟩ := value_D_coord hfg hh'
  obtain ⟨_,ht₀,ht₁⟩ := value_D_coord hfg ht'
  apply mul_left_cancel₀ (mul_ne_zero hh₀ ht₀)
  linear_combination
    value x η * he -
    value x (D ℂ F t) * deriv (w.chartRead h) (extChartAt 𝓘(ℂ) w x) * (hh₁ η hη) +
    value x (D ℂ F h) * deriv (w.chartRead t) (extChartAt 𝓘(ℂ) w x) * (ht₁ η hη)

end General

variable [HasCanonicalDivisor (K := ℂ) (F := F)] {n : ℕ} (f : Frame ℂ F n)
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  {o w : Place ℂ F} {t : F}

include hF in
/-- The diagonal expansion is valid for every rational uniformizer at w. -/
theorem Frame.exists_coeff_diagonal_of_ord (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (hwo : w ≠ o) (ht : w.ord t = 1) :
    let e := extChartAt 𝓘(ℂ) w
    ∃ R : ℂ × ℂ → ℂ, AnalyticAt ℂ R (e w,e w) ∧
      ∀ᶠ p in 𝓝 (w,w), p.1 ≠ p.2 → f.coeff hfg o t p.1 p.2 =
        1 / (p.1.evalAt t - p.2.evalAt t) + R (e p.1,e p.2) := by
  intro e
  obtain ⟨h,hh,_,R,hR,hr⟩ := Frame.exists_coeff_diagonal hF f hfg ho hw hwo
  obtain ⟨ha,_,hd⟩ := chartRead_simple_zero hF hh
  obtain ⟨ta,_,td⟩ := chartRead_simple_zero hF ht
  obtain ⟨K,hK,hk⟩ := exists_analyticAt_kernel_sub ha ta hd td
  let G := fun p : ℂ × ℂ ↦ deriv (w.chartRead h) p.1
  let T := fun p : ℂ × ℂ ↦ deriv (w.chartRead t) p.1
  have hg : AnalyticAt ℂ G (e w,e w) := ha.deriv.comp_of_eq analyticAt_fst rfl
  have hτ : AnalyticAt ℂ T (e w,e w) := ta.deriv.comp_of_eq analyticAt_fst rfl
  refine ⟨fun p ↦ (R p * G p + K p) / T p, ((hR.mul hg).add hK).div hτ td,?_⟩
  have hc : Tendsto (fun p : X × X ↦ (e p.1,e p.2)) (𝓝 (w,w)) (𝓝 (e w,e w)) :=
    ((continuousAt_extChartAt w).tendsto.comp (continuousAt_fst (p := (w,w)))).prodMk_nhds
      ((continuousAt_extChartAt w).tendsto.comp (continuousAt_snd (p := (w,w))))
  have hs : ∀ᶠ x in 𝓝 w, x ∈ e.source :=
    (isOpen_extChartAt_source w).mem_nhds (mem_extChartAt_source w)
  have he := eventually_coeff_mul_deriv hF hfg hh ht
  have hv : ∀ᶠ v in 𝓝 w, ∀ i, v ≠ f.point i := eventually_ne_finite (fun i ↦ (hw i).symm)
  have hu : ∀ᶠ x in 𝓝 w, x ≠ o := isOpen_ne.mem_nhds hwo
  filter_upwards [hr, hc.eventually hk, hc.eventually (hτ.continuousAt.eventually_ne td),
    ((he.and hs).and hu).prodMk_nhds (hs.and hv)] with p hr' hk' hn hmem hne
  obtain ⟨⟨⟨he',hs₁⟩,hu'⟩,hs₂,hv'⟩ := hmem
  have hcoord : e p.1 ≠ e p.2 := fun hs ↦ hne (e.injOn hs₁ hs₂ hs)
  specialize hk' hcoord
  simp only [Place.chartRead_apply, show extChartAt 𝓘(ℂ) w = e from rfl, e.left_inv hs₁,
    e.left_inv hs₂] at hk'
  have hc' : f.coeff hfg o h p.1 p.2 * G (e p.1,e p.2) =
      f.coeff hfg o t p.1 p.2 * T (e p.1,e p.2) :=
    he' _ (f.kernel_regular hfg ho (fun i ↦ (hv' i).symm) hu' hne)
  rw [hr' hne] at hc'
  rw [← sub_eq_iff_eq_add',eq_div_iff hn,sub_mul,← hc']
  unfold G T
  rw [← hk']
  ring

#print axioms value_D_coord
#print axioms eventually_deriv_chartRead_mul_value
#print axioms eventually_coeff_mul_deriv
#print axioms Frame.exists_coeff_diagonal_of_ord

end
end Paper60.OggPort.Cauchy
