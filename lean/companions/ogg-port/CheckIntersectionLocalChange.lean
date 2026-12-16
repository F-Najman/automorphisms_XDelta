import CheckIntersectionLocal

/-! # Independence of the separating coordinate

A holomorphic change of local coordinate and its inverse are locally
Lipschitz. Away from the distinguished point the factors are units. A
uniform bound on the central fibre then controls the entire moving product
by properness. This argument allows both ramification and collisions.
-/

set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Paper60.OggPort
open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface Asymptotics
open scoped Manifold Topology
noncomputable section

private theorem analyticOrderNatAt_le_of_isBigO {f g : ℂ → ℂ} {z : ℂ}
    (hf : AnalyticAt ℂ f z) (hg : AnalyticAt ℂ g z)
    (hf' : analyticOrderAt f z ≠ ⊤) (hg' : analyticOrderAt g z ≠ ⊤)
    (ho : f =O[𝓝 z] g) : analyticOrderNatAt g z ≤ analyticOrderNatAt f z := by
  by_contra! h
  have ht : Tendsto (fun w => w - z) (𝓝 z) (𝓝 0) := by
    have h₀ := (continuousAt_id.sub (continuousAt_const (y := z)) (x := z)).tendsto
    change Tendsto _ _ (𝓝 (z - z)) at h₀
    rw [sub_self] at h₀
    exact h₀
  have hl := (isLittleO_pow_pow (𝕜 := ℂ) h).comp_tendsto ht
  apply hl.not_isBigO _ ((hf.isTheta_pow_sub hf').isBigO_symm.trans
    (ho.trans (hg.isTheta_pow_sub hg').isBigO))
  exact ((eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ)).frequently.filter_mono
    nhdsWithin_le_nhds).mono fun w hw => pow_ne_zero _ (sub_ne_zero.mpr hw)

private theorem uniform_fibre_bound {S T : Type*} [TopologicalSpace S] [TopologicalSpace T]
    {p : S → T} (hp : IsClosedMap p) (x : T) (hfin : (p ⁻¹' {x}).Finite)
    {f g : S → ℂ} (h : ∀ s ∈ p ⁻¹' {x}, f =O[𝓝 s] g) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝 x, ∀ s ∈ p ⁻¹' {t}, ‖f s‖ ≤ C * ‖g s‖ := by
  have aux (F : Set S) (hF : F.Finite) (ho : ∀ s ∈ F, f =O[𝓝 s] g) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ s ∈ F, ∀ᶠ w in 𝓝 s, ‖f w‖ ≤ C * ‖g w‖ := by
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨0, le_rfl, by simp⟩
    | @insert s F _ _ ih =>
      obtain ⟨C, hC, hc⟩ := ih (fun w hw => ho w (mem_insert_of_mem _ hw))
      obtain ⟨D, _, hd⟩ := (ho s (mem_insert _ _)).exists_pos
      refine ⟨max C D, hC.trans (le_max_left _ _), ?_⟩
      intro w hw
      rcases mem_insert_iff.mp hw with rfl | hw
      · exact hd.bound.mono fun t ht => ht.trans
          (mul_le_mul_of_nonneg_right (le_max_right _ _) (norm_nonneg _))
      · exact (hc w hw).mono fun t ht => ht.trans
          (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))
  obtain ⟨C, hC, hc⟩ := aux _ hfin h
  exact ⟨C, hC, hp.eventually_nhds_fiber x hc⟩

private theorem norm_prod_map_bound {S : Type*} (M : Multiset S)
    {f g : S → ℂ} {C : ℝ} (hC : 0 ≤ C) (h : ∀ s ∈ M, ‖f s‖ ≤ C * ‖g s‖) :
    ‖(M.map f).prod‖ ≤ C ^ M.card * ‖(M.map g).prod‖ := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons s M ih =>
    simp only [Multiset.map_cons, Multiset.prod_cons, norm_mul, Multiset.card_cons, pow_succ]
    refine (mul_le_mul (h s (by simp)) (ih fun t ht => h t (by simp [ht]))
      (norm_nonneg _) (mul_nonneg hC (norm_nonneg _))).trans_eq ?_
    ring

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y]

omit [IsManifold 𝓘(ℂ) 1 Z] in
private theorem incidenceProduct_isBigO (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B) (z : Z)
    {g h : X → ℂ} (hg : ContinuousAt g (B z)) (hh : ContinuousAt h (B z))
    (hgc : ∀ y ∈ b '' (a ⁻¹' {A z}), ContinuousAt g y)
    (hhc : ∀ y ∈ b '' (a ⁻¹' {A z}), ContinuousAt h y)
    (hgs : ∀ y ∈ b '' (a ⁻¹' {A z}), g y = g (B z) → y = B z)
    (hhs : ∀ y ∈ b '' (a ⁻¹' {A z}), h y = h (B z) → y = B z)
    {φ : ℂ → ℂ} (hφ : AnalyticAt ℂ φ (g (B z))) (he : h =ᶠ[𝓝 (B z)] φ ∘ g) :
    incidenceProduct a b A B z h =O[𝓝 (chartAt ℂ z z)] incidenceProduct a b A B z g := by
  let p : X × Y → X × X := fun s => (s.1, a s.2)
  let d (u : X → ℂ) (s : X × Y) := u s.1 - u (b s.2)
  have hp : Continuous p := continuous_fst.prodMk (a.holomorphic.continuous.comp continuous_snd)
  have hfin : (p ⁻¹' {(B z, A z)}).Finite := by
    apply ((a.finite_fiber (A z)).image (Prod.mk (B z))).subset
    rintro ⟨w, y⟩ hmem
    change (w, a y) = (B z, A z) at hmem
    exact ⟨y, congrArg Prod.snd hmem, Prod.ext (congrArg Prod.fst hmem).symm rfl⟩
  have ho : ∀ s ∈ p ⁻¹' {(B z, A z)}, d h =O[𝓝 s] d g := by
    rintro ⟨w, y⟩ hmem
    change (w, a y) = (B z, A z) at hmem
    obtain ⟨rfl, hy⟩ := Prod.mk.inj hmem
    have hym : b y ∈ b '' (a ⁻¹' {A z}) := ⟨y, hy, rfl⟩
    have ht : Tendsto (fun s : X × Y => b s.2) (𝓝 (B z, y)) (𝓝 (b y)) :=
      (b.holomorphic.continuous.comp continuous_snd).continuousAt
    by_cases hby : b y = B z
    · rw [hby] at ht
      obtain ⟨K, U, hU, hK⟩ := hφ.contDiffAt.exists_lipschitzOnWith
      have ht' : Tendsto Prod.fst (𝓝 (B z, y)) (𝓝 (B z)) := continuousAt_fst
      refine IsBigO.of_bound K ?_
      filter_upwards [ht.eventually he, ht'.eventually he,
        ht.eventually (hg hU), ht'.eventually (hg hU)] with s h₁ h₂ h₃ h₄
      simp only [d, h₁, h₂, comp_apply, ← dist_eq_norm]
      exact hK.dist_le_mul _ h₄ _ h₃
    · have h₁ : ContinuousAt (d h) (B z, y) :=
        (hh.tendsto.comp (continuousAt_fst (p := (B z,y))).tendsto).sub ((hhc _ hym).tendsto.comp ht)
      have h₂ : ContinuousAt (d g) (B z, y) :=
        (hg.tendsto.comp (continuousAt_fst (p := (B z,y))).tendsto).sub ((hgc _ hym).tendsto.comp ht)
      have h₃ : d h (B z, y) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (hhs _ hym) hby))
      have h₄ : d g (B z, y) ≠ 0 := sub_ne_zero.mpr (Ne.symm (mt (hgs _ hym) hby))
      exact ((h₁.isTheta (F := ℂ) h₃).trans (h₂.isTheta h₄).symm).isBigO
  obtain ⟨C, hC, hc⟩ := uniform_fibre_bound hp.isClosedMap _ hfin ho
  let c := chartAt ℂ z
  have hz : z ∈ c.source := mem_chart_source ℂ z
  have ht : Tendsto c.symm (𝓝 (c z)) (𝓝 z) := by
    simpa only [c.left_inv hz] using (c.symm.continuousAt (c.map_source hz)).tendsto
  have hw := ((hB z).continuousAt.tendsto.comp ht).prodMk_nhds
    ((hA z).continuousAt.tendsto.comp ht)
  refine IsBigO.of_bound (C ^ degree a) ?_
  filter_upwards [hw.eventually hc] with t ht'
  simp only [incidenceProduct, Multiset.map_map]
  rw [← a.card_fiberMultiset (A (c.symm t))]
  apply norm_prod_map_bound _ hC
  intro y hy
  have hay := ((mem_fiberMultiset (a.finite_fiber _)).mp hy).1
  exact ht' (B (c.symm t), y) (Prod.ext rfl hay)

private theorem analytic_unit_of_order_eq {F G : ℂ → ℂ} {z : ℂ}
    (hF : AnalyticAt ℂ F z) (hG : AnalyticAt ℂ G z)
    (hF' : analyticOrderAt F z ≠ ⊤) (hG' : analyticOrderAt G z ≠ ⊤)
    (he : analyticOrderNatAt F z = analyticOrderNatAt G z) :
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U z ∧ U z ≠ 0 ∧ G =ᶠ[𝓝 z] fun t => U t * F t := by
  obtain ⟨f, hf, hf₀, hef⟩ := hF.analyticOrderAt_ne_top.mp hF'
  obtain ⟨g, hg, hg₀, heg⟩ := hG.analyticOrderAt_ne_top.mp hG'
  refine ⟨fun t => g t / f t, hg.div hf hf₀, div_ne_zero hg₀ hf₀, ?_⟩
  filter_upwards [hef, heg, hf.continuousAt.eventually_ne hf₀] with t ht ht' ht₀
  simp only [ht, ht', he, smul_eq_mul]
  field_simp

/-- Use any analytic local coordinate at B z, extended holomorphically to a
neighbourhood of the other images of the central fibre, with values there
distinct from the value at B z. The maps φ and ψ give the coordinate
changes in the two directions near B z. -/
theorem incidenceProduct_change_coordinate (a b : FiniteHolomorphicMap Y X)
    {A B : Z → X} (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z)
    {h : X → ℂ}
    (hh : ∀ y ∈ b '' (a ⁻¹' {A z}), ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h t)
    (hhs : ∀ y ∈ b '' (a ⁻¹' {A z}), h y = h (B z) → y = B z)
    {φ ψ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ (chartAt ℂ (B z) (B z))) (hψ : AnalyticAt ℂ ψ (h (B z)))
    (eφ : h =ᶠ[𝓝 (B z)] φ ∘ (chartAt ℂ (B z)))
    (eψ : (chartAt ℂ (B z) : X → ℂ) =ᶠ[𝓝 (B z)] ψ ∘ h) :
    ((localIntersectionMultiplicity a b A B z : ℕ∞) =
      analyticOrderAt (incidenceProduct a b A B z h) (chartAt ℂ z z)) ∧
    ∃ U : ℂ → ℂ, AnalyticAt ℂ U (chartAt ℂ z z) ∧ U (chartAt ℂ z z) ≠ 0 ∧
      incidenceProduct a b A B z h =ᶠ[𝓝 (chartAt ℂ z z)] fun t =>
        U t * incidenceProduct a b A B z (incidenceCoordinate a b (A z) (B z)) t := by
  let g := incidenceCoordinate a b (A z) (B z)
  let c := chartAt ℂ z
  let d := chartAt ℂ (B z)
  obtain ⟨hg, hs⟩ := incidenceCoordinate_spec a b (A z) (B z)
  have eg : g =ᶠ[𝓝 (B z)] d := hs.mono fun _ hy => hy.1
  have hd : ContinuousAt d (B z) := d.continuousAt (mem_chart_source ℂ (B z))
  have hg' := hd.congr eg.symm
  have hh' := (hφ.continuousAt.comp (f := d) hd).congr eφ.symm
  have hgc (y) (hy : y ∈ b '' (a ⁻¹' {A z})) : ContinuousAt g y :=
    (hg y hy).self_of_nhds.continuousAt
  have hhc (y) (hy : y ∈ b '' (a ⁻¹' {A z})) : ContinuousAt h y :=
    (hh y hy).self_of_nhds.continuousAt
  have hgs (y) (_ : y ∈ b '' (a ⁻¹' {A z})) (hey : g y = g (B z)) : y = B z :=
    (hs.self_of_nhds.2 y).mp (hey.trans eg.self_of_nhds)
  have hgh := incidenceProduct_isBigO a b hA hB z hg' hh' hgc hhc hgs hhs
    (φ := φ) (by rw [eg.self_of_nhds]; exact hφ) (eφ.trans (eg.symm.fun_comp φ))
  have hhg := incidenceProduct_isBigO a b hA hB z hh' hg' hhc hgc hhs hgs hψ (eg.trans eψ)
  have hc : z ∈ c.source := mem_chart_source ℂ z
  have ht : Tendsto (fun t => B (c.symm t)) (𝓝 (c z)) (𝓝 (B z)) := by
    simpa only [Function.comp_def, c.left_inv hc] using
      (hB.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))).tendsto
  have hv : AnalyticAt ℂ (fun t => d (B (c.symm t))) (c z) :=
    analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall hB)
  have han := analyticAt_incidenceProduct a b (B := B) hA z hh
    ((hφ.comp_of_eq hv (by rw [c.left_inv hc])).congr (ht.eventually eφ.symm))
  let F := incidenceProduct a b A B z g
  let G := incidenceProduct a b A B z h
  have hF : AnalyticAt ℂ F (c z) := (incidenceProduct_germ a b hA hB z).1
  have hF' : analyticOrderAt F (c z) ≠ ⊤ := by
    rw [show analyticOrderAt F (c z) = _ from
      (localIntersectionMultiplicity_spec a b hA hB hfin z).symm]
    simp
  have hG' : analyticOrderAt G (c z) ≠ ⊤ := by
    intro ht0
    apply hF'
    obtain ⟨C, _, hC⟩ := hhg.exists_pos
    apply analyticOrderAt_eq_top.mpr
    filter_upwards [hC.bound, analyticOrderAt_eq_top.mp ht0] with t he he'
    change ‖F t‖ ≤ C * ‖G t‖ at he
    simpa [he'] using he
  have he := le_antisymm
    (analyticOrderNatAt_le_of_isBigO han hF hG' hF' hgh)
    (analyticOrderNatAt_le_of_isBigO hF han hF' hG' hhg)
  refine ⟨?_, analytic_unit_of_order_eq hF han hF' hG' he⟩
  rw [localIntersectionMultiplicity_spec a b hA hB hfin z,
    ← Nat.cast_analyticOrderNatAt hF', ← Nat.cast_analyticOrderNatAt hG']
  exact congrArg Nat.cast he

/-- The order computed in any separating coordinate is the local multiplicity. -/
theorem localIntersectionMultiplicity_eq_of_coordinate (a b : FiniteHolomorphicMap Y X)
    {A B : Z → X} (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z)
    {h : X → ℂ}
    (hh : ∀ y ∈ b '' (a ⁻¹' {A z}), ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) h t)
    (hhs : ∀ y ∈ b '' (a ⁻¹' {A z}), h y = h (B z) → y = B z)
    {φ ψ : ℂ → ℂ}
    (hφ : AnalyticAt ℂ φ (chartAt ℂ (B z) (B z))) (hψ : AnalyticAt ℂ ψ (h (B z)))
    (eφ : h =ᶠ[𝓝 (B z)] φ ∘ (chartAt ℂ (B z)))
    (eψ : (chartAt ℂ (B z) : X → ℂ) =ᶠ[𝓝 (B z)] ψ ∘ h) :
    (localIntersectionMultiplicity a b A B z : ℕ∞) =
      analyticOrderAt (incidenceProduct a b A B z h) (chartAt ℂ z z) :=
  (incidenceProduct_change_coordinate a b hA hB hfin z hh hhs hφ hψ eφ eψ).1

#print axioms incidenceProduct_change_coordinate
#print axioms localIntersectionMultiplicity_eq_of_coordinate

end
end Paper60.OggPort
