import CheckIntersectionLogSlices
import TauCeti.Analysis.Complex.RiemannSurface.Branch.Values
import TauCeti.Analysis.Complex.RiemannSurface.LocalNormalForm

/-! # Orders along the unramified horizontal slices

Over a regular value the first projection has a holomorphic inverse on
each sheet. A factor vanishes simply where the other projection and
the moving parameter are also unramified.
-/

set_option autoImplicit false
set_option maxHeartbeats 550000
namespace Paper60.OggPort
open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology
noncomputable section
variable {X Y : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]

omit [T2Space X] [T2Space Y] in
theorem deriv_chart_ne_zero {f : Y → X} {q : Y}
    (hf : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) f) (h : localMultiplicity f q = 1)
    {e : OpenPartialHomeomorph Y ℂ} {d : OpenPartialHomeomorph X ℂ}
    (he : e ∈ maximalAtlas 𝓘(ℂ) 1 Y) (hd : d ∈ maximalAtlas 𝓘(ℂ) 1 X)
    (hq : q ∈ e.source) (h' : f q ∈ d.source) :
    deriv (fun s => d (f (e.symm s))) (e q) ≠ 0 := by
  have ha := analyticAt_chart_comp_comp_symm he hd hq h' (.of_forall hf)
  rw [← ha.analyticOrderAt_sub_eq_one_iff_deriv_ne_zero, e.left_inv hq]
  rw [localMultiplicity_eq_analyticOrderNatAt he hd hq h' (.of_forall hf),
    analyticOrderNatAt, ENat.toNat_eq_iff one_ne_zero, Nat.cast_one] at h
  exact h

omit [T2Space X] [T2Space Y] in
private theorem exists_branch (a b : FiniteHolomorphicMap Y X)
    {t : ℂ} {H : ℂ → X} (hH : ContinuousAt H t)
    {d : OpenPartialHomeomorph X ℂ}
    (hd : d ∈ maximalAtlas 𝓘(ℂ) 1 X) (ht : H t ∈ d.source)
    (hf : AnalyticAt ℂ (d ∘ H) t) (hd' : deriv (d ∘ H) t ≠ 0)
    {g : X → ℂ} {q : Y} (hg : ∀ᶠ r in 𝓝 (b q), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g r)
    (hq : a q = H t) (ha : localMultiplicity a q = 1)
    {W : Set Y} (hW : W ∈ 𝓝 q) :
    ∃ s : ℂ → Y, s t = q ∧ (∀ᶠ x in 𝓝 t, s x ∈ W ∧ a (s x) = H x) ∧
      AnalyticAt ℂ (g ∘ b ∘ s) t ∧
      (∀ c : OpenPartialHomeomorph X ℂ, c ∈ maximalAtlas 𝓘(ℂ) 1 X → b q ∈ c.source →
        g =ᶠ[𝓝 (b q)] c → localMultiplicity b q = 1 → deriv (g ∘ b ∘ s) t ≠ 0) := by
  obtain ⟨e, he, hqe, heq, hsub, hpow⟩ := exists_chart_eq_pow_localMultiplicity
    (.of_forall a.holomorphic) (a.not_eventuallyConst q) hd (hq.symm ▸ ht) hW
  let v : ℂ → ℂ := fun x => d (H x) - d (H t)
  have hv : AnalyticAt ℂ v t := hf.sub analyticAt_const
  have hvt : v t = e q := (sub_self _).trans heq.symm
  have hvd : deriv v t ≠ 0 := by
    change deriv (fun x => (d ∘ H) x - d (H t)) t ≠ 0
    rw [deriv_sub_const]
    exact hd'
  have hg' : AnalyticAt ℂ (g ∘ b ∘ e.symm) (e q) := by
    have hh : ∀ᶠ u in 𝓝 q, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ b) u :=
      ((b.holomorphic q).continuousAt.eventually hg).mono fun u hu => hu.comp u (b.holomorphic u)
    simpa [chartAt_self_eq, Function.comp_def] using
      analyticAt_chart_comp_comp_symm he (chart_mem_maximalAtlas (g (b q))) hqe
        (mem_chart_source ℂ (g (b q))) hh
  refine ⟨e.symm ∘ v, by rw [comp_apply, hvt, e.left_inv hqe], ?_, hg'.comp_of_eq hv hvt, ?_⟩
  · have hm : v t ∈ e.target := hvt.symm ▸ e.map_source hqe
    filter_upwards [hv.continuousAt.eventually (e.open_target.mem_nhds hm),
      hH.eventually (d.open_source.mem_nhds ht)] with x hx hx'
    have h₁ := e.map_target hx
    obtain ⟨h₂, h₃⟩ := hpow _ h₁
    refine ⟨hsub h₁, d.injOn h₂ hx' ?_⟩
    rw [ha, pow_one, e.right_inv hx, hq] at h₃
    exact sub_left_inj.mp h₃
  · intro c hc hbc he' hb
    have hs : (g ∘ b ∘ e.symm) =ᶠ[𝓝 (e q)] fun u => c (b (e.symm u)) :=
      ((b.holomorphic q).continuousAt.tendsto.comp (e.tendsto_symm hqe)).eventually he'
    have hn : deriv (g ∘ b ∘ e.symm) (v t) ≠ 0 := by
      rw [hvt, hs.deriv_eq]
      exact deriv_chart_ne_zero b.holomorphic hb he hc hqe hbc
    change deriv ((g ∘ b ∘ e.symm) ∘ v) t ≠ 0
    rw [deriv_comp t (by rw [hvt]; exact hg'.differentiableAt) hv.differentiableAt]
    exact mul_ne_zero hn hvd

omit [T2Space X] [T2Space Y] in
private theorem prod_fiber_regular (a : FiniteHolomorphicMap Y X)
    (x : X) (h : x ∉ a.branchValues) (f : Y → ℂ) :
    ((fiberMultiset a x).map f).prod = ∏ y ∈ (a.finite_fiber x).toFinset, f y := by
  rw [fiberMultiset_eq_sum (a.finite_fiber x), ← Multiset.coe_mapAddMonoidHom,
    map_sum, Multiset.prod_sum]
  refine Finset.prod_congr rfl fun y hy => ?_
  rw [(a.notMem_branchValues_iff _).mp h y ((a.finite_fiber x).mem_toFinset.mp hy)]
  simp

private theorem order_prod_simple {ι : Type*} (S : Finset ι) (f : ι → ℂ → ℂ) (t : ℂ)
    (h : ∀ i ∈ S, AnalyticAt ℂ (f i) t) (hd : ∀ i ∈ S, f i t = 0 → deriv (f i) t ≠ 0) :
    meromorphicOrderAt (fun x => ∏ i ∈ S, f i x) t =
      (((S.filter (fun i => f i t = 0)).card : ℤ) : WithTop ℤ) := by
  classical
  rw [show (fun x => ∏ i ∈ S, f i x) = ∏ i ∈ S, f i from by ext; simp,
    meromorphicOrderAt_prod (fun i hi => (h i hi).meromorphicAt), ← Finset.sum_boole]
  push_cast
  apply Finset.sum_congr rfl
  intro i hi
  rw [(h i hi).meromorphicOrderAt_eq]
  by_cases he : f i t = 0
  · have hw := (h i hi).analyticOrderAt_sub_eq_one_of_deriv_ne_zero (hd i hi he)
    simp only [he, sub_zero] at hw
    simp [he, hw]
  · simp [he, (h i hi).analyticOrderAt_eq_zero.mpr he]

variable [CompactSpace Y] [PreconnectedSpace X]

theorem order_moving_fiber (a b : FiniteHolomorphicMap Y X)
    {t : ℂ} {H : ℂ → X} (hH : ContinuousAt H t)
    {d c : OpenPartialHomeomorph X ℂ}
    (hd : d ∈ maximalAtlas 𝓘(ℂ) 1 X) (ht : H t ∈ d.source)
    (hf : AnalyticAt ℂ (d ∘ H) t) (hd' : deriv (d ∘ H) t ≠ 0)
    {g : X → ℂ} (hg : ∀ q, a q = H t → ∀ᶠ r in 𝓝 (b q), MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g r)
    (w : X) (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 X) (hw : w ∈ c.source)
    (hgc : g =ᶠ[𝓝 w] c) (hs : ∀ y, g y = g w ↔ y = w)
    (ha : H t ∉ a.branchValues) (hb : w ∉ b.branchValues) :
    meromorphicOrderAt (fun x => ((fiberMultiset a (H x)).map
      (fun q => g w - g (b q))).prod) t =
      (({q | a q = H t ∧ b q = w}.ncard : ℤ) : WithTop ℤ) := by
  classical
  let F := (a.finite_fiber (H t)).toFinset
  obtain ⟨W, hW, hdis⟩ := (a.finite_fiber (H t)).t2_separation
  have hm (q) (hq : q ∈ F) : a q = H t := (a.finite_fiber _).mem_toFinset.mp hq
  obtain ⟨q₀, _, _⟩ := a.nonconstant
  let : Nonempty Y := ⟨q₀⟩
  choose! s hs₀ hs₁ hs₂ hs₃ using fun q (hq : q ∈ F) =>
    exists_branch a b hH hd ht hf hd' (hg q (hm q hq)) (hm q hq)
      ((a.notMem_branchValues_iff _).mp ha q (hm q hq)) ((hW q).2.mem_nhds (hW q).1)
  let f := fun q x => g w - g (b (s q x))
  have he : (fun x => ((fiberMultiset a (H x)).map (fun q => g w - g (b q))).prod)
      =ᶠ[𝓝 t] fun x => ∏ q ∈ F, f q x := by
    filter_upwards [F.eventually_all.mpr hs₁,
      hH.eventually (a.isOpen_branchValues_compl.mem_nhds ha)] with x hx hx'
    have hin : InjOn (fun q => s q x) (↑F : Set Y) := by
      intro q hq p hp hqp
      change s q x = s p x at hqp
      by_contra hn
      exact Set.disjoint_left.mp (hdis (hm q hq) (hm p hp) hn)
        (hx q hq).1 (hqp.symm ▸ (hx p hp).1)
    have hF : F.image (fun q => s q x) = (a.finite_fiber (H x)).toFinset := by
      apply Finset.eq_of_subset_of_card_le
      · intro y hy
        obtain ⟨q,hq,rfl⟩ := Finset.mem_image.mp hy
        exact (a.finite_fiber _).mem_toFinset.mpr (hx q hq).2
      · rw [Finset.card_image_of_injOn hin, (a.card_fiber_eq_degree_iff _).mpr hx']
        exact ((a.card_fiber_eq_degree_iff _).mpr ha).symm.le
    rw [prod_fiber_regular a _ hx', ← hF, Finset.prod_image hin]
  have hzero (q) (hq : q ∈ F) : f q t = 0 ↔ b q = w := by
    simp only [f, hs₀ q hq, sub_eq_zero, eq_comm (a := g w), hs]
  have hfe : ↑(F.filter fun q => f q t = 0) = {q | a q = H t ∧ b q = w} := by
    ext q
    simp only [Finset.mem_coe, Finset.mem_filter, Set.mem_ofPred_eq]
    exact and_congr_right_iff.mpr (fun hq => hzero q hq) |>.trans
      (and_congr_left_iff.mpr fun _ => (a.finite_fiber _).mem_toFinset)
  rw [meromorphicOrderAt_congr (he.filter_mono nhdsWithin_le_nhds), ← hfe,
    Set.ncard_coe_finset]
  apply order_prod_simple
  · intro q hq
    exact analyticAt_const.sub (hs₂ q hq)
  · intro q hq h₀
    have hq' := (hzero q hq).mp h₀
    have hn := hs₃ q hq c hc (hq'.symm ▸ hw) (hq'.symm ▸ hgc)
      ((b.notMem_branchValues_iff _).mp hb q hq')
    unfold f
    rw [deriv_const_sub]
    exact neg_ne_zero.mpr hn

omit [CompactSpace Y] [PreconnectedSpace X] [T2Space X] [T2Space Y] in
theorem order_fixed_fiber (a b : FiniteHolomorphicMap Y X)
    {t : ℂ} {H : ℂ → X} {g : X → ℂ}
    (hf : AnalyticAt ℂ (g ∘ H) t) (hd : deriv (g ∘ H) t ≠ 0)
    (hs : ∀ y, g y = g (H t) ↔ y = H t)
    (w : X) (hb : w ∉ b.branchValues) :
    meromorphicOrderAt (fun x => ((fiberMultiset b w).map
      (fun q => g (H x) - g (a q))).prod) t =
      (({q | a q = H t ∧ b q = w}.ncard : ℤ) : WithTop ℤ) := by
  classical
  let F := (b.finite_fiber w).toFinset
  let f := fun q x => g (H x) - g (a q)
  have he : ↑(F.filter fun q => f q t = 0) = {q | a q = H t ∧ b q = w} := by
    ext q
    simp only [F, f, Finset.mem_coe, Finset.mem_filter, Set.Finite.mem_toFinset,
      Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, sub_eq_zero,
      eq_comm (a := g (H t)), hs, and_comm]
  rw [← he, Set.ncard_coe_finset]
  simp_rw [prod_fiber_regular b w hb]
  apply order_prod_simple F f
  · intro q _
    exact hf.sub analyticAt_const
  · intro q _ _
    unfold f
    rw [deriv_sub_const]
    exact hd

#print axioms order_moving_fiber
#print axioms order_fixed_fiber

end
end Paper60.OggPort
