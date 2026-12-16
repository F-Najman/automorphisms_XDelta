import CheckIntersectionFixed
import CheckIntersectionSheetChange

/-! # The kernel expansion away from the evaluation frame

Both the diagonal and the fixed pole are allowed, including when they
meet. The fixed pole contributes the negative ramification index.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 140000

namespace Paper60.OggPort.Cauchy

open Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology Classical

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]
  {F : Type} [Field F] [Algebra ℂ F] [AlgebraicCurve.IsCurveOver ℂ F]
  [AlgebraicCurve.HasCanonicalDivisor (K := ℂ) (F := F)] {n : ℕ} (f : Frame ℂ F n)
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  (e : MeromorphicFunction X ≃ₐ[ℂ] F)
  (a b A B : FiniteHolomorphicMap Y X) (o : X)

local notation "E" => analyticToNativePlaceEquiv e

/-- The simple pole expansion in analytic coordinates on X × X. -/
theorem native_kernel_germ (x y : X)
    (ho : ∀ i, f.point i ≠ E o) (hy : ∀ i, f.point i ≠ E y) :
    let d := chartAt ℂ x
    let l := chartAt ℂ y
    let h := (E x).dCoordFn
    ∃ R : ℂ × ℂ → ℂ, AnalyticAt ℂ R (d x, l y) ∧
      ∀ᶠ p : X × X in 𝓝 (x,y), p.1 ≠ p.2 → p.1 ≠ o →
        f.coeff hfg (E o) h (E p.1) (E p.2) =
          (if x = y then 1 / ((E p.1).evalAt h - (E p.2).evalAt h) else 0) -
          (if x = o then 1 / (E p.1).evalAt h else 0) + R (d p.1,l p.2) := by
  intro d l h
  obtain ⟨_, _, _, _, _, _, hF, hc, hi, hE⟩ := native_place_charts e
  obtain ⟨R,hR,he⟩ := Frame.exists_coeff_germ hF f hfg ho hy (E x).ord_dCoordFn
  have ht (x : X) : ∀ᶠ y in 𝓝 x, extChartAt 𝓘(ℂ) (E x) (E y) = chartAt ℂ x y := by
    let c := chartAt ℂ x
    have hx : x ∈ c.source := mem_chart_source ℂ x
    have hu := (isOpen_extChartAt_target (I := 𝓘(ℂ)) (E x)).mem_nhds
      (mem_extChartAt_target (I := 𝓘(ℂ)) (E x))
    rw [hc] at hu
    filter_upwards [c.open_source.mem_nhds hx, (c.continuousAt hx).preimage_mem_nhds hu]
      with y hcy hy'
    have hh := (extChartAt 𝓘(ℂ) (E x)).right_inv
      (show c y ∈ (extChartAt 𝓘(ℂ) (E x)).target from hy')
    rw [hi, c.left_inv hcy] at hh
    exact hh
  refine ⟨R, by rwa [hc, hc] at hR, ?_⟩
  have hs : Tendsto (fun p : X × X => (E p.1,E p.2)) (𝓝 (x,y)) (𝓝 (E x,E y)) :=
    (hE.continuous.continuousAt.tendsto.comp (continuous_fst.tendsto (x,y))).prodMk_nhds
      (hE.continuous.continuousAt.tendsto.comp (continuous_snd.tendsto (x,y)))
  filter_upwards [hs.eventually he, (continuous_fst.tendsto (x,y)).eventually (ht x), (continuous_snd.tendsto (x,y)).eventually (ht y)]
    with p hp hp₁ hp₂
  intro hne hno
  have h₀ := hp ((E).injective.ne hne) ((E).injective.ne hno)
  simpa only [Equiv.apply_eq_iff_eq, hp₁, hp₂] using h₀

omit [IsManifold 𝓘(ℂ) 1 Y] in
private theorem eventually_avoid (z : Y) {S : Set Y} (hS : S.Finite) :
    ∀ᶠ t in 𝓝 (chartAt ℂ z z), t ≠ chartAt ℂ z z → (chartAt ℂ z).symm t ∉ S := by
  let c := chartAt ℂ z
  have hc : c z ∈ c.target := c.map_source (mem_chart_source ℂ z)
  have he : (c '' S \ {c z})ᶜ ∈ 𝓝 (c z) :=
    ((hS.image c).sdiff (t := {c z})).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [he, c.open_target.mem_nhds hc] with t ht ht'
  exact fun hn hs => ht ⟨⟨c.symm t,hs,c.right_inv ht'⟩, hn⟩

private theorem combine (s p : Prop) [Decidable s] [Decidable p] (x y d r t m L : ℂ)
    (ht : t ≠ 0) (he : d / x = m * t⁻¹ + L) :
    ((if s then 1 / (x-y) else 0) - (if p then 1 / x else 0) + r) * d =
      (if s then d / (x-y) else 0) + t⁻¹ * (t * (r*d) - (if p then m + t*L else 0)) := by
  have hi := inv_mul_cancel₀ ht
  by_cases hp : p
  · rw [ite_eq_left hp, ite_eq_left hp]
    split <;> simp only [div_eq_mul_inv] at he ⊢ <;> linear_combination -he + (L - r*d) * hi
  · rw [ite_eq_right hp, ite_eq_right hp]
    simp only [div_eq_mul_inv]
    split <;> linear_combination -(r*d) * hi

theorem hasSheetExpansion_ordinary (z q : Y)
    (ho : ∀ i, f.point i ≠ E o) (hy : ∀ i, f.point i ≠ E (b q)) (hq : a q = A z)
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) :
    HasSheetExpansion a b A B z q (sheetCoeff f hfg e b B o (chartAt ℂ z))
      (0 - (if B z = o then (localMultiplicity B z : ℂ) else 0)) := by
  let c := chartAt ℂ z
  let w := c z
  let d := chartAt ℂ (B z)
  let l := chartAt ℂ (b q)
  let h := (E (B z)).dCoordFn
  let u := fun t => (E (B (c.symm t))).evalAt h
  have hc : z ∈ c.source := mem_chart_source ℂ z
  have ht : Tendsto (fun t => B (c.symm t)) (𝓝 w) (𝓝 (B z)) :=
    (B.holomorphic z).continuousAt.tendsto.comp (c.tendsto_symm hc)
  have hu : AnalyticAt ℂ u w := analyticAt_native_param e B.holomorphic (E (B z)).ord_dCoordFn
  obtain ⟨R,hR,he⟩ := native_kernel_germ f hfg e o (B z) (b q) ho hy
  obtain ⟨L,hL,hlog⟩ := logDeriv_native_param e B z
  let H := fun (t : ℂ) (y : Y) =>
    (t-w) * (R (d (B (c.symm t)), l (b y)) * deriv u t) -
    (if B z = o then (localMultiplicity B z : ℂ) + (t-w) * L t else 0)
  have hu' := native_coord_simple e (B z)
  refine HasSheetExpansion.of_coordinate hq hfin (fun x => (E x).evalAt h) hu'.1 hu'.2.2 H ?_ ?_ ?_
  · simp [H,w,c]
  · have h₁ : AnalyticAt ℂ (fun t => d (B (c.symm t))) w :=
      analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall B.holomorphic)
    have h₂ : AnalyticAt ℂ (fun t => l (b ((chartAt ℂ q).symm t))) (chartAt ℂ q q) :=
      analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall b.holomorphic)
    have hp₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => d (B (c.symm p.1))) (w,chartAt ℂ q q) :=
      h₁.comp_of_eq analyticAt_fst rfl
    have hp₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => l (b ((chartAt ℂ q).symm p.2))) (w,chartAt ℂ q q) :=
      h₂.comp_of_eq analyticAt_snd rfl
    have h₃ : AnalyticAt ℂ (fun p : ℂ × ℂ =>
        R (d (B (c.symm p.1)), l (b ((chartAt ℂ q).symm p.2)))) (w,chartAt ℂ q q) :=
      hR.comp_of_eq (hp₁.prod hp₂)
        (by simp [w,d,l,c.left_inv hc,(chartAt ℂ q).left_inv (mem_chart_source ℂ q)])
    apply ((analyticAt_fst.sub analyticAt_const).mul (h₃.mul (hu.deriv.comp_of_eq analyticAt_fst rfl))).sub
    split
    · exact analyticAt_const.add ((analyticAt_fst.sub analyticAt_const).mul (hL.comp_of_eq analyticAt_fst rfl))
    · exact analyticAt_const
  · intro _ _ _
    have ht' : Tendsto (fun p : ℂ × Y => (B (c.symm p.1),b p.2)) (𝓝 (w,q)) (𝓝 (B z,b q)) :=
      (ht.comp (continuous_fst.tendsto (w,q))).prodMk_nhds ((b.holomorphic q).continuousAt.tendsto.comp (continuous_snd.tendsto (w,q)))
    obtain ⟨_, _, _, _, _, _, hF, _, _, hE⟩ := native_place_charts e
    have hv := (hE.continuous.continuousAt.tendsto.comp ht).eventually
      (eventually_simple_coordinate hF (E (B z)).ord_dCoordFn)
    have hb : ∀ᶠ y in 𝓝 q, ∀ i, f.point i ≠ E (b y) := by
      exact eventually_all.mpr fun i => ((hE.continuous.continuousAt.tendsto.comp
        (b.holomorphic q).continuousAt.tendsto).eventually (eventually_ne_nhds (hy i).symm)).mono
          fun _ h' => Ne.symm h'
    have h₀ := eventually_avoid z (B.finite_fiber o)
    rw [eventually_nhdsWithin_iff] at hlog
    have hc' := c.open_target.mem_nhds (c.map_source hc)
    have ht₁ := continuous_fst.tendsto (w,q)
    have ht₂ := continuous_snd.tendsto (w,q)
    filter_upwards [ht'.eventually he, ht₁.eventually hv, ht₂.eventually hb,
      ht₁.eventually (eventually_avoid z hfin), ht₁.eventually h₀, ht₁.eventually hlog,
      ht₁.eventually hc'] with p hp hv' hb' hn hno hL' hpc
    intro ht ha
    have hx : B (c.symm p.1) ≠ b p.2 := fun hh => hn ht ⟨_,ha,hh.symm⟩
    have hy' : B (c.symm p.1) ≠ o := hno ht
    have hk := hp hx hy'
    have heq : deriv u p.1 / u p.1 = (localMultiplicity B z : ℂ) * (p.1-w)⁻¹ + L p.1 := hL' ht
    rw [sheetCoeff_eq f hfg e b B o c (chart_mem_maximalAtlas z) hpc p.2 ho hb' hy' hx hv', hk]
    dsimp only [H]
    exact combine (B z = b q) (B z = o) (u p.1) ((E (b p.2)).evalAt h) (deriv u p.1)
      (R (d (B (c.symm p.1)),l (b p.2))) (p.1-w) (localMultiplicity B z : ℂ) (L p.1)
      (sub_ne_zero.mpr ht) heq

#print axioms native_kernel_germ
#print axioms hasSheetExpansion_ordinary

end
end Paper60.OggPort.Cauchy
