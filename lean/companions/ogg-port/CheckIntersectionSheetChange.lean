import CheckIntersectionSheet
import CheckIntersectionLogCoordinate

/-! # Changing a local coordinate on one sheet

A native uniformizer need only be regular at the centre of evaluation.
When the other point lies there too, the difference between the two
Cauchy kernels is holomorphic along the whole diagonal. Elsewhere the
separating coordinate already makes its denominator a unit.
-/

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace Paper60.OggPort.Cauchy

open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology Classical

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y]

omit [IsManifold 𝓘(ℂ) 1 Y] in
private theorem avoid_chart (z : Y) {S : Set Y} (hS : S.Finite) :
    ∀ᶠ t in 𝓝 (chartAt ℂ z z), t ≠ chartAt ℂ z z → (chartAt ℂ z).symm t ∉ S := by
  let c := chartAt ℂ z
  have hc := c.map_source (mem_chart_source ℂ z)
  have he : (c '' S \ {c z})ᶜ ∈ 𝓝 (c z) :=
    ((hS.image c).sdiff (t := {c z})).isClosed.isOpen_compl.mem_nhds (by simp)
  filter_upwards [he,c.open_target.mem_nhds hc] with t ht hct
  exact fun hn h => ht ⟨⟨c.symm t, h, c.right_inv hct⟩, hn⟩

omit [IsManifold 𝓘(ℂ) 1 X] [CompactSpace X] [T2Space X] in
private theorem analytic_path (b : FiniteHolomorphicMap Y X) (q : Y) (g : X → ℂ)
    (hg : ∀ᶠ y in 𝓝 (b q), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g y) :
    AnalyticAt ℂ (fun t => g (b ((chartAt ℂ q).symm t))) (chartAt ℂ q q) := by
  have hh : ∀ᶠ u in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ b) u :=
    ((b.holomorphic q).continuousAt.eventually hg).mono fun u hu => hu.comp u (b.holomorphic u)
  simpa [chartAt_self_eq, Function.comp_def] using
    analyticAt_chart_comp_comp_symm (chart_mem_maximalAtlas q)
      (chart_mem_maximalAtlas (g (b q))) (mem_chart_source ℂ q)
      (mem_chart_source ℂ (g (b q))) hh

private theorem exists_sheet_difference {a b A B : FiniteHolomorphicMap Y X}
    {z q : Y} (hq : a q = A z) (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite)
    (h : X → ℂ)
    (hh : AnalyticAt ℂ (h ∘ (chartAt ℂ (B z)).symm) (chartAt ℂ (B z) (B z)))
    (hh' : deriv (h ∘ (chartAt ℂ (B z)).symm) (chartAt ℂ (B z) (B z)) ≠ 0) :
    let c := chartAt ℂ z
    let w := c z
    let g := incidenceCoordinate a b (A z) (B z)
    let v := fun t => g (B (c.symm t))
    let u := fun t => h (B (c.symm t))
    ∃ D : ℂ → Y → ℂ,
      AnalyticAt ℂ (fun p : ℂ × ℂ => D p.1 ((chartAt ℂ q).symm p.2)) (w,chartAt ℂ q q) ∧
      ∀ᶠ p : ℂ × Y in 𝓝 (w,q), p.1 ≠ w → a p.2 = A (c.symm p.1) →
        (if B z = b q then deriv u p.1 / (u p.1 - h (b p.2)) else 0) -
          deriv v p.1 / (v p.1 - g (b p.2)) = D p.1 p.2 := by
  let c := chartAt ℂ z
  let w := c z
  let d := chartAt ℂ (B z)
  let e := chartAt ℂ q
  let g := incidenceCoordinate a b (A z) (B z)
  let v := fun t => g (B (c.symm t))
  let u := fun t => h (B (c.symm t))
  let l := fun t => g (b (e.symm t))
  have hc := mem_chart_source ℂ z
  have hd := mem_chart_source ℂ (B z)
  have he := mem_chart_source ℂ q
  have ht : Tendsto (fun t => B (c.symm t)) (𝓝 w) (𝓝 (B z)) :=
    (B.holomorphic z).continuousAt.tendsto.comp (c.tendsto_symm hc)
  obtain ⟨hg,hsep⟩ := incidenceCoordinate_spec a b (A z) (B z)
  have hgs : ∀ᶠ y in 𝓝 (B z), g y = d y ∧ ∀ x, g x = d y ↔ x = y := hsep
  have hv : AnalyticAt ℂ v w := by
    have hv' : AnalyticAt ℂ (fun t => d (B (c.symm t))) w :=
      analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall B.holomorphic)
    exact hv'.congr ((ht.eventually hgs).mono fun _ h' => h'.1.symm)
  have hl : AnalyticAt ℂ l (e q) := analytic_path b q g (hg _ ⟨q,hq,rfl⟩)
  have hvw : v w = d (B z) := by
    change g (B (c.symm (c z))) = _
    rw [c.left_inv hc]
    exact hgs.self_of_nhds.1
  have hlq : l (e q) = g (b q) := by simp only [l,e.left_inv he]
  have hv₁ : AnalyticAt ℂ (fun p : ℂ × ℂ => v p.1) (w,e q) := hv.comp_of_eq analyticAt_fst rfl
  have hv₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => deriv v p.1) (w,e q) :=
    hv.deriv.comp_of_eq analyticAt_fst rfl
  have hl₂ : AnalyticAt ℂ (fun p : ℂ × ℂ => l p.2) (w,e q) := hl.comp_of_eq analyticAt_snd rfl
  by_cases heq : B z = b q
  · let f := h ∘ d.symm
    have hf : AnalyticAt ℂ f (d (B z)) := hh
    have hf' : deriv f (d (B z)) ≠ 0 := hh'
    have hfg : ∀ᶠ y in 𝓝 (B z), h y = f (g y) := by
      filter_upwards [hgs, d.open_source.mem_nhds hd] with y hy hy'
      simp only [f,comp_apply,hy.1,d.left_inv hy']
    have hue : u =ᶠ[𝓝 w] f ∘ v := ht.eventually hfg
    have hb : Tendsto b (𝓝 q) (𝓝 (B z)) := heq.symm ▸ (b.holomorphic q).continuousAt.tendsto
    have hbt : Tendsto (fun y => g (b y)) (𝓝 q) (𝓝 (d (B z))) :=
      ((d.continuousAt hd).tendsto.comp hb).congr' ((hb.eventually hgs).mono fun _ hy => hy.1.symm)
    have hvt : Tendsto v (𝓝 w) (𝓝 (d (B z))) := hvw ▸ hv.continuousAt.tendsto
    have hpt : Tendsto (fun p : ℂ × Y => (v p.1,g (b p.2))) (𝓝 (w,q)) (𝓝 (d (B z),d (B z))) :=
      (hvt.comp (continuousAt_fst (p := (w,q)))).prodMk_nhds (hbt.comp (continuousAt_snd (p := (w,q))))
    obtain ⟨F,hF,hFe⟩ := exists_analyticAt_kernel_sub_inv hf hf'
    refine ⟨fun t y => F (v t,g (b y)) * deriv v t, ?_, ?_⟩
    · have h₁ : (v w,l (e q)) = (d (B z),d (B z)) := by
        rw [hvw,hlq,← heq,hgs.self_of_nhds.1]
      exact (hF.comp_of_eq (hv₁.prod hl₂) h₁).mul hv₂
    · have ht₁ : Tendsto Prod.fst (𝓝 (w,q)) (𝓝 w) := continuousAt_fst
      have ht₂ : Tendsto Prod.snd (𝓝 (w,q)) (𝓝 q) := continuousAt_snd
      filter_upwards [hpt.eventually hFe,ht₁.eventually hue.eventuallyEq_nhds,
        ht₁.eventually hv.eventually_analyticAt, (hvt.comp ht₁).eventually hf.eventually_analyticAt,
        (hb.comp ht₂).eventually hfg, (ht.comp ht₁).eventually hgs,
        ht₁.eventually (avoid_chart z hfin)] with p hp hu' hv' hf₁ hfb hs havoid
      intro hn ha
      have hn' : v p.1 ≠ g (b p.2) := by
        intro hzero
        have hby := (hs.2 (b p.2)).mp (hzero.symm.trans hs.1)
        exact havoid hn ⟨p.2,ha,hby⟩
      have hud : deriv u p.1 = deriv f (v p.1) * deriv v p.1 :=
        hu'.deriv_eq.trans (hf₁.differentiableAt.hasDerivAt.comp p.1
          hv'.differentiableAt.hasDerivAt).deriv
      change (if B z = b q then deriv u p.1 / (u p.1 - h (b p.2)) else 0) -
        deriv v p.1 / (v p.1 - g (b p.2)) = F (v p.1,g (b p.2)) * deriv v p.1
      simp only [comp_apply] at hfb
      rw [ite_eq_left heq,hud,hu'.self_of_nhds,comp_apply,hfb,← hp hn']
      simp only [div_eq_mul_inv]
      ring
  · have hn : v w - l (e q) ≠ 0 := by
      rw [hvw,hlq]
      exact sub_ne_zero.mpr fun h' => heq ((hgs.self_of_nhds.2 (b q)).mp h'.symm).symm
    refine ⟨fun t y => -(deriv v t / (v t - g (b y))), (hv₂.div (hv₁.sub hl₂) hn).neg, ?_⟩
    exact .of_forall fun _ _ _ => by rw [ite_eq_right heq,zero_sub]

/-- A local expansion using any uniformizing coordinate at the evaluation
point implies the intrinsic sheet expansion. No coordinate is required at
the moving pole if the two centres differ. -/
theorem HasSheetExpansion.of_coordinate {a b A B : FiniteHolomorphicMap Y X}
    {z q : Y} {K : ℂ → Y → ℂ} {r : ℂ}
    (hq : a q = A z) (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite)
    (h : X → ℂ)
    (hh : AnalyticAt ℂ (h ∘ (chartAt ℂ (B z)).symm) (chartAt ℂ (B z) (B z)))
    (hh' : deriv (h ∘ (chartAt ℂ (B z)).symm) (chartAt ℂ (B z) (B z)) ≠ 0)
    (H : ℂ → Y → ℂ) (hr : H (chartAt ℂ z z) q = r)
    (hH : AnalyticAt ℂ (fun p : ℂ × ℂ => H p.1 ((chartAt ℂ q).symm p.2))
      (chartAt ℂ z z,chartAt ℂ q q))
    (he : let c := chartAt ℂ z
      let w := c z
      let u := fun t => h (B (c.symm t))
      ∀ᶠ p : ℂ × Y in 𝓝 (w,q), p.1 ≠ w → a p.2 = A (c.symm p.1) →
        K p.1 p.2 = (if B z = b q then deriv u p.1 / (u p.1 - h (b p.2)) else 0) +
          (p.1-w)⁻¹ * H p.1 p.2) :
    HasSheetExpansion a b A B z q K r := by
  let w := chartAt ℂ z z
  obtain ⟨D,hD,hde⟩ := exists_sheet_difference hq hfin h hh hh'
  refine ⟨fun t y => H t y + (t-w) * D t y, ?_, ?_, ?_⟩
  · simp only [w,hr,sub_self,zero_mul,add_zero]
  · exact hH.add ((analyticAt_fst.sub analyticAt_const).mul hD)
  · filter_upwards [he,hde] with p hp hd
    intro hn ha
    rw [hp hn ha, ← hd hn ha, mul_add, ← mul_assoc, inv_mul_cancel₀ (sub_ne_zero.mpr hn), one_mul]
    ring

#print axioms HasSheetExpansion.of_coordinate
end
end Paper60.OggPort.Cauchy
