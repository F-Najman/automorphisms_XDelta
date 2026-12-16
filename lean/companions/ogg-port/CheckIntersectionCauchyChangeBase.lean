import CheckIntersectionCauchyChange

/-! # The two singular parts of the Cauchy differential

An auxiliary base place separates the fixed and moving poles, including
the case where those poles meet at the central point.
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


variable [HasCanonicalDivisor (K := ℂ) (F := F)] {n : ℕ} (f : Frame ℂ F n)
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  {x a o w v : Place ℂ F} {t : F}

omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] in
theorem Frame.coeff_sub (ha : ∀ i, f.point i ≠ a)
    (ho : ∀ i, f.point i ≠ o) (hv : ∀ i, f.point i ≠ v)
    (hxa : x ≠ a) (hxo : x ≠ o) (hxv : x ≠ v)
    {c : ℂ} (ht : x.ord (t - algebraMap ℂ F c) = 1) :
    f.coeff hfg a t x v - f.coeff hfg a t x o = f.coeff hfg o t x v := by
  have hf := hfg
  obtain ⟨z,hz,hfd⟩ := hf
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
  let : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hs := value_sub x (f.kernel_regular hfg ha hv hxa hxv)
    (f.kernel_regular hfg ha ho hxa hxo)
  rw [f.kernel_sub hfg ha hv ho, f.value_kernel hfg ho hv hxo hxv ht,
      f.value_kernel hfg ha hv hxa hxv ht,f.value_kernel hfg ha ho hxa hxo ht, ← mul_sub] at hs
  exact mul_left_cancel₀ (value_D_of_simple_zero hfg ht).1 hs.symm

include hfg in
omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] in
theorem Frame.exists_base_avoiding (x o w : X) :
    ∃ a : X, (∀ i, f.point i ≠ a) ∧ x ≠ a ∧ o ≠ a ∧ w ≠ a := by
  classical
  obtain ⟨z,hz,hfd⟩ := hfg
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
  let : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hRR : FunctionFieldRiemannRoch ℂ F :=
    functionFieldRiemannRoch_of_isAlgClosed_of_transcendental hz hfd
  let : Infinite X := infinite_place (ell_zero_eq_one hRR) hz
  obtain ⟨a,ha⟩ := Infinite.exists_notMem_finset
    (insert x (insert o (insert w (Finset.univ.image f.point))))
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and, not_or,
    not_exists] at ha
  exact ⟨a,ha.2.2.2,Ne.symm ha.1,Ne.symm ha.2.1,Ne.symm ha.2.2.1⟩

open scoped Classical in
include hF in
private theorem Frame.exists_coeff_move (ha : ∀ i, f.point i ≠ a)
    (hw : ∀ i, f.point i ≠ w) (hwa : w ≠ a) (hxa : x ≠ a) (ht : x.ord t = 1) :
    let e := extChartAt 𝓘(ℂ) x
    let u := extChartAt 𝓘(ℂ) w
    ∃ R : ℂ × ℂ → ℂ, AnalyticAt ℂ R (e x,u w) ∧
      ∀ᶠ p in 𝓝 (x,w), p.1 ≠ p.2 → f.coeff hfg a t p.1 p.2 =
        (if x = w then 1 / (p.1.evalAt t - p.2.evalAt t) else 0) + R (e p.1,u p.2) := by
  by_cases hxw : x = w
  · subst w
    simpa only [ite_true] using Frame.exists_coeff_diagonal_of_ord hF f hfg ha hw hwa ht
  · intro e u
    refine ⟨_,Frame.analyticAt_coeff_off_diagonal hF f hfg ha hw hwa hxa hxw ht,?_⟩
    have hs : ∀ᶠ z in 𝓝 x, z ∈ e.source :=
      (isOpen_extChartAt_source x).mem_nhds (mem_extChartAt_source x)
    have hu : ∀ᶠ z in 𝓝 w, z ∈ u.source :=
      (isOpen_extChartAt_source w).mem_nhds (mem_extChartAt_source w)
    filter_upwards [hs.prodMk_nhds hu] with p hp _
    rw [ite_eq_right hxw,zero_add,e.left_inv hp.1,u.left_inv hp.2]

open scoped Classical in
include hF in
/-- Uniform local expression of the Cauchy differential. Either or both
singular terms can occur, including when x = w = o. -/
theorem Frame.exists_coeff_germ (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (ht : x.ord t = 1) :
    let e := extChartAt 𝓘(ℂ) x
    let u := extChartAt 𝓘(ℂ) w
    ∃ R : ℂ × ℂ → ℂ, AnalyticAt ℂ R (e x,u w) ∧
      ∀ᶠ p in 𝓝 (x,w), p.1 ≠ p.2 → p.1 ≠ o → f.coeff hfg o t p.1 p.2 =
        (if x = w then 1 / (p.1.evalAt t - p.2.evalAt t) else 0) -
        (if x = o then 1 / (p.1.evalAt t) else 0) + R (e p.1,u p.2) := by
  intro e u
  obtain ⟨a,ha,hxa,hoa,hwa⟩ := f.exists_base_avoiding hfg x o w
  obtain ⟨R,hR,hr⟩ := Frame.exists_coeff_move hF f hfg ha hw hwa hxa ht
  obtain ⟨S,hS,hs⟩ := Frame.exists_coeff_move hF f hfg ha ho hoa hxa ht
  let b := extChartAt 𝓘(ℂ) o o
  have hsat : AnalyticAt ℂ (fun p : ℂ × ℂ ↦ S (p.1,b)) (e x,u w) :=
    hS.comp_of_eq (analyticAt_fst.prod analyticAt_const) rfl
  refine ⟨fun p ↦ R p - S (p.1,b),hR.sub hsat,?_⟩
  have htend : Tendsto (fun p : X × X ↦ (p.1,o)) (𝓝 (x,w)) (𝓝 (x,o)) :=
    continuousAt_fst.tendsto.prodMk_nhds tendsto_const_nhds
  have hxb : ∀ᶠ z in 𝓝 x, z ≠ a := isOpen_ne.mem_nhds hxa
  have hf := eventually_ne_finite (fun i ↦ (hw i).symm)
  filter_upwards [hr,htend.eventually hs,
    (hxb.and (eventually_simple_coordinate hF ht)).prodMk_nhds hf] with p h₁ h₂ h₃ hne hno
  have hconst : (if x = o then 1 / (p.1.evalAt t - o.evalAt t) else 0) =
      (if x = o then 1 / p.1.evalAt t else 0) := by
    by_cases h : x = o
    · have hzero := (chartRead_simple_zero hF ht).2.1
      rw [Place.chartRead_apply,extChartAt_to_inv,h] at hzero
      rw [hzero,sub_zero]
    · simp [h]
  rw [← f.coeff_sub hfg ha ho (fun i ↦ (h₃.2 i).symm) h₃.1.1 hno hne h₃.1.2,
    h₁ hne,h₂ hno,hconst]
  unfold b
  ring

include hF in
theorem Frame.exists_coeff_base (ho : ∀ i, f.point i ≠ o)
    (hw : ∀ i, f.point i ≠ w) (hwo : w ≠ o) (ht : o.ord t = 1) :
    let e := extChartAt 𝓘(ℂ) o
    let u := extChartAt 𝓘(ℂ) w
    ∃ R : ℂ × ℂ → ℂ, AnalyticAt ℂ R (e o,u w) ∧
      ∀ᶠ p in 𝓝 (o,w), p.1 ≠ o → f.coeff hfg o t p.1 p.2 =
        -1 / p.1.evalAt t + R (e p.1,u p.2) := by
  classical
  obtain ⟨R,hR,hr⟩ := Frame.exists_coeff_germ hF f hfg ho hw ht
  refine ⟨R,hR,?_⟩
  have hn : ∀ᶠ p in 𝓝 (o,w), p.1 ≠ p.2 := isClosed_diagonal.isOpen_compl.mem_nhds hwo.symm
  filter_upwards [hn,hr] with p hp hr' hne
  simpa only [ite_eq_right hwo.symm,ite_true,zero_sub,neg_div] using hr' hp hne

#print axioms Frame.coeff_sub
#print axioms Frame.exists_base_avoiding
#print axioms Frame.exists_coeff_germ
#print axioms Frame.exists_coeff_base

end
end Paper60.OggPort.Cauchy
