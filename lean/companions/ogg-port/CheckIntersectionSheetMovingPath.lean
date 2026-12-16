import CheckIntersectionCauchyChangeBase
import CheckIntersectionMovingPole
import CheckIntersectionDerivative

/-! # The moving pole along a path in the space of places -/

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


open P2MW.S_AlgebraicCurve_exists_ordDifferential_ge_neg_one_and_evalAt_eq_of_degree_eq_zero.ThirdKindResidueDivisor.Place
variable [HasCanonicalDivisor (K := ℂ) (F := F)] (f : Frame ℂ F (genus ℂ F))
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  {w : ℂ} {o x₀ v₀ : Place ℂ F} {x v : ℂ → Place ℂ F}


include hfg in
omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
  [HasCanonicalDivisor (K := ℂ) (F := F)] in
private theorem coeff_linear {t : F} {c a b : ℂ} {η μ ν : ΩF}
    (ht : x₀.ord (t - algebraMap ℂ F c) = 1)
    (hη : 0 ≤ x₀.ordDifferential η) (hμ : 0 ≤ x₀.ordDifferential μ)
    (hν : 0 ≤ x₀.ordDifferential ν) (he : a • η = a • μ + b • ν) :
    a * x₀.evalAt (Place.diffCoeff t η) =
      a * x₀.evalAt (Place.diffCoeff t μ) + b * x₀.evalAt (Place.diffCoeff t ν) := by
  obtain ⟨_,hne,hv⟩ := value_D_coord hfg ht
  obtain ⟨z,hz,hfd⟩ := hfg
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
  let : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have he' : a * value x₀ η = a * value x₀ μ + b * value x₀ ν := by
    have h₁ := mem_of_ord_nonneg x₀ (f := x₀.differentialCoeff η) hη
    have h₂ := mem_of_ord_nonneg x₀ (f := x₀.differentialCoeff μ) hμ
    have h₃ := mem_of_ord_nonneg x₀ (f := x₀.differentialCoeff ν) hν
    have h := congrArg (value x₀) he
    simp only [value,
      P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof.differentialCoeff_add,
      differentialCoeff_smul_algebraMap, evalAt_add x₀ (isRational x₀)
        (mul_mem (x₀.algebraMap_mem' a) h₂) (mul_mem (x₀.algebraMap_mem' b) h₃),
      evalAt_algebraMap_mul_of_mem x₀ (isRational x₀) a h₁,
      evalAt_algebraMap_mul_of_mem x₀ (isRational x₀) a h₂,
      evalAt_algebraMap_mul_of_mem x₀ (isRational x₀) b h₃] at h
    exact h
  rw [hv η hη,hv μ hμ,hv ν hν] at he'
  apply mul_left_cancel₀ hne
  linear_combination he'

include hF in
omit [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [HasCanonicalDivisor (K := ℂ) (F := F)] in
theorem analyticAt_evalAt_path (hxc : Tendsto x (𝓝 w) (𝓝 x₀)) (hx : x w = x₀)
    (hxa : AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) x₀ (x s)) w)
    {t : F} (ht : t ∈ x₀.toValuationSubring) :
    AnalyticAt ℂ (fun s ↦ (x s).evalAt t) w := by
  have h := Place.analyticAt_evalAt_extChartAt_symm_of_mem F hF x₀ ht
  refine (h.comp_of_eq hxa (by rw [hx])).congr ?_
  have he := (isOpen_extChartAt_source (I := 𝓘(ℂ)) x₀).mem_nhds (mem_extChartAt_source x₀)
  filter_upwards [hxc.eventually he] with s hs
  rw [Function.comp_apply, (extChartAt 𝓘(ℂ) x₀).left_inv hs]

include hF in
private theorem Frame.analyticAt_coeff_path (ho : ∀ i, f.point i ≠ o)
    (hv : ∀ i, f.point i ≠ v₀) (hvo : v₀ ≠ o) (hxo : x₀ ≠ o) (hxv : x₀ ≠ v₀)
    (hxc : Tendsto x (𝓝 w) (𝓝 x₀)) (hx : x w = x₀)
    (hxa : AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) x₀ (x s)) w)
    (hvc : Tendsto v (𝓝 w) (𝓝 v₀)) (hv' : v w = v₀)
    (hva : AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) v₀ (v s)) w) :
    AnalyticAt ℂ (fun s ↦ f.coeff hfg o x₀.dCoordFn (x s) (v s)) w := by
  have hh := Frame.analyticAt_coeff_off_diagonal hF f hfg ho hv hvo hxo hxv x₀.ord_dCoordFn
  refine (hh.comp_of_eq (hxa.prod hva) (by rw [hx,hv'])).congr ?_
  have he (u : X) := (isOpen_extChartAt_source (I := 𝓘(ℂ)) u).mem_nhds (mem_extChartAt_source u)
  filter_upwards [hxc.eventually (he x₀),hvc.eventually (he v₀)] with s hs hs'
  rw [Function.comp_apply, (extChartAt 𝓘(ℂ) x₀).left_inv hs,
    (extChartAt 𝓘(ℂ) v₀).left_inv hs']

include hfg in
omit [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
  [HasCanonicalDivisor (K := ℂ) (F := F)] in
theorem evalAt_diffCoeff_dCoordFn (x : X) (η : ΩF) :
    x.evalAt (Place.diffCoeff x.dCoordFn η) = value x η := by
  obtain ⟨z,hz,hfd⟩ := hfg
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional hz hfd
  let : Algebra.IsAlgebraic (IntermediateField.adjoin ℂ ({z} : Set F)) F :=
    Algebra.IsAlgebraic.of_finite _ _
  let : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hh := Place.diffCoeff_smul_D_of_ord_ne_zero z x (ne_zero_of_eq_one x.ord_dCoordFn) η
  rw [← x.dCoord_eq_D_dCoordFn] at hh
  rw [value, x.differentialCoeff_unique hh.symm]

include hF in
/-- A moving pole traverses the j-th frame point without ramification. The
coefficient along an arbitrary regular path in the first variable has at most a
simple pole, with value of the polar numerator given by the dual basis. -/
theorem Frame.moving_path (j : Fin (genus ℂ F)) (ho : ∀ i, f.point i ≠ o)
    (hxo : x₀ ≠ o) (hxj : x₀ ≠ f.point j)
    (hxc : Tendsto x (𝓝 w) (𝓝 x₀)) (hx : x w = x₀)
    (hxa : AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) x₀ (x s)) w)
    (hvc : Tendsto v (𝓝 w) (𝓝 (f.point j))) (hv : v w = f.point j)
    (hva : AnalyticAt ℂ (fun s ↦ extChartAt 𝓘(ℂ) (f.point j) (v s)) w)
    (hd : deriv (fun s ↦ (v s).evalAt (f.point j).dCoordFn) w ≠ 0) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U w ∧
      U w = value x₀ (f.basis j) / deriv (fun s ↦ (v s).evalAt (f.point j).dCoordFn) w ∧
      ∀ᶠ s in 𝓝[≠] w, (∀ i, f.point i ≠ v s) ∧ (x s).ord (x₀.dCoordFn -
        algebraMap ℂ F ((x s).evalAt x₀.dCoordFn)) = 1 ∧
        (s-w) * f.coeff hfg o x₀.dCoordFn (x s) (v s) = U s := by
  obtain ⟨g,h,R,hgo,hgj,hord,h₀,hR,hR₀,hRn,he⟩ :=
    Frame.moving_pole hF hfg f j ho
  let H := fun s ↦ (v s).evalAt h
  let d := deriv (fun s ↦ (v s).evalAt (f.point j).dCoordFn) w
  have hm := mem_of_ord_nonneg (f.point j) (f := h) (by rw [hord]; norm_num)
  have ha : AnalyticAt ℂ H w := analyticAt_evalAt_path hF hvc hv hva hm
  have hz : H w = 0 := by unfold H; rw [hv,h₀]
  have hu := analyticAt_evalAt_path hF hvc hv hva
    (mem_of_ord_nonneg (f.point j) (f := (f.point j).dCoordFn)
      (by rw [Place.ord_dCoordFn]; norm_num))
  have hdH : deriv H w = R 0 * d := by
    rw [hR₀]
    exact (hasDerivAt_evalAt_of_coord hfg hF hvc hv hu.differentiableAt.hasDerivAt hm).deriv
  let D₀ := dslope H w
  have hD : AnalyticAt ℂ D₀ w := ha.dslope w
  have hd₀ : D₀ w = R 0 * d := (dslope_same H w).trans hdH
  have hdne : D₀ w ≠ 0 := hd₀.symm ▸ mul_ne_zero hRn hd
  have hs (s : ℂ) : (s-w) * D₀ s = H s := by
    simpa only [smul_eq_mul,hz,sub_zero] using sub_smul_dslope H w s
  have htend : Tendsto v (𝓝[≠] w) (𝓝[≠] (f.point j)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hvc.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin,
      (hD.continuousAt.eventually_ne hdne).filter_mono nhdsWithin_le_nhds] with s hne hs'
    intro heq
    have hh : H s = 0 := by unfold H; rw [show v s = f.point j from heq,h₀]
    exact (mul_ne_zero (sub_ne_zero.mpr (show s ≠ w from hne)) hs') ((hs s).trans hh)
  have hG := Frame.analyticAt_coeff_path hF g hfg hgo hgj (ho j) hxo hxj hxc hx hxa hvc hv hva
  let α := fun s ↦ (x s).evalAt (Place.diffCoeff x₀.dCoordFn (f.basis j : ΩF))
  obtain ⟨z,hz',hfd⟩ := id hfg
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional hz' hfd
  let : ∀ v : Place ℂ F, v.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have hb (u : X) : 0 ≤ u.ordDifferential (f.basis j : ΩF) :=
    ord_nonneg_of_mem u (differentialCoeff_mem (f.basis j).property u)
  have hα : AnalyticAt ℂ α w := analyticAt_evalAt_path hF hxc hx hxa
    (value_diffCoeff_of_simple_zero hfg
      (show x₀.ord (x₀.dCoordFn - algebraMap ℂ F 0) = 1 by simpa using x₀.ord_dCoordFn)
      (hb x₀)).1
  have hα₀ : α w = value x₀ (f.basis j) := by
    unfold α
    rw [hx,evalAt_diffCoeff_dCoordFn hfg]
  refine ⟨fun s ↦ (s-w) * g.coeff hfg o x₀.dCoordFn (x s) (v s) +
    R (H s) * α s / D₀ s, ((analyticAt_id.sub analyticAt_const).mul hG).add
      (((hR.comp_of_eq ha hz).mul hα).div hD hdne),?_,?_⟩
  · dsimp only
    rw [sub_self,zero_mul,zero_add,hz,hα₀,hd₀,mul_div_mul_left _ _ hRn]
  have hf : ∀ᶠ s in 𝓝[≠] w, ∀ i, f.point i ≠ v s := by
    refine eventually_all.mpr fun i ↦ ?_
    by_cases hij : i = j
    · subst i
      exact (htend.eventually self_mem_nhdsWithin).mono fun _ hs ↦
        Ne.symm (show _ ≠ f.point j from hs)
    exact ((hvc.eventually_ne (f.injective.ne (Ne.symm hij))).filter_mono
      nhdsWithin_le_nhds).mono fun _ hn ↦ Ne.symm hn
  have hg := hvc.eventually (eventually_ne_finite (fun i ↦ (hgj i).symm))
  have hxv : ∀ᶠ s in 𝓝 w, x s ≠ v s :=
    (hxc.prodMk_nhds hvc).eventually (isClosed_diagonal.isOpen_compl.mem_nhds hxj)
  have ht := hxc.eventually (eventually_simple_coordinate hF x₀.ord_dCoordFn)
  filter_upwards [htend.eventually he,hf,((hg.and hxv).and
    ((hxc.eventually_ne hxo).and ht)).filter_mono nhdsWithin_le_nhds,
    (hD.continuousAt.eventually_ne hdne).filter_mono nhdsWithin_le_nhds]
    with s h₁ h₂ h₃ h₄
  obtain ⟨⟨hg',hxv'⟩,hxo',ht'⟩ := h₃
  refine ⟨h₂,ht',?_⟩
  have hlin := coeff_linear hfg ht' (f.kernel_regular hfg ho h₂ hxo' hxv')
    (g.kernel_regular hfg hgo (fun i ↦ (hg' i).symm) hxo' hxv') (hb _) h₁
  change H s * f.coeff hfg o x₀.dCoordFn (x s) (v s) =
    H s * g.coeff hfg o x₀.dCoordFn (x s) (v s) + R (H s) * α s at hlin
  rw [← sub_eq_iff_eq_add',eq_div_iff h₄]
  linear_combination hlin + (f.coeff hfg o x₀.dCoordFn (x s) (v s) -
    g.coeff hfg o x₀.dCoordFn (x s) (v s)) * (hs s)

#print axioms analyticAt_evalAt_path
#print axioms evalAt_diffCoeff_dCoordFn
#print axioms Frame.moving_path

end
end Paper60.OggPort.Cauchy
