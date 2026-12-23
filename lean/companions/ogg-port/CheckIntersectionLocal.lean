import HeckeFibres
import CheckFiberThreshold
import Mathlib.Analysis.Analytic.Order

/-! # Local intersection with a finite holomorphic correspondence

For two maps A, B on a parameter curve Z, evaluate the characteristic
polynomial of a separating coordinate on the ramification-weighted fibre of
a at A(t), after applying b, at the same coordinate of B(t). Its analytic
order at z is finite when the incidence locus is finite.
-/
set_option autoImplicit false
set_option maxHeartbeats 900000

namespace Paper60.OggPort

open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface
open Paper60.GonalityBridge
open scoped Manifold Topology

noncomputable section

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y] [PreconnectedSpace Y]

omit [PreconnectedSpace X] in
/-- A local coordinate at one point, made constant near the other members of
a finite set. Near the distinguished point, equality in this coordinate detects
equality with an arbitrary point of the surface. -/
private theorem separating_coordinate (x : X) (F : Set X) (hF : F.Finite) :
    ∃ g : X → ℂ, (∀ y ∈ F, ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) ∧
      ∀ᶠ y in 𝓝 x, g y = chartAt ℂ x y ∧ ∀ t, g t = chartAt ℂ x y ↔ t = y := by
  classical
  let c := chartAt ℂ x
  have hx : x ∈ c.source := mem_chart_source ℂ x
  obtain ⟨v, hv⟩ := exists_ne (c x)
  obtain ⟨U, hU, hcl, hsub⟩ := exists_mem_nhds_isClosed_subset
    (inter_mem (c.open_source.mem_nhds hx)
      ((hF.sdiff (t := {x})).isClosed.isOpen_compl.mem_nhds (by simp)))
  let g : X → ℂ := fun t => if t ∈ U then c t else v
  have he : g =ᶠ[𝓝 x] c := by
    filter_upwards [hU] with t ht using ite_eq_left ht
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    by_cases h : y = x
    · subst y
      filter_upwards [he.eventuallyEq_nhds, c.open_source.mem_nhds hx] with t ht hc
      exact (mdifferentiableAt_of_mem_maximalAtlas (chart_mem_maximalAtlas x) hc).congr_of_eventuallyEq ht
    · have hnot : y ∉ U := fun hmem => (hsub hmem).2 ⟨hy, h⟩
      have he' : g =ᶠ[𝓝 y] fun _ => v := by
        filter_upwards [hcl.isOpen_compl.mem_nhds hnot] with t ht using ite_eq_right ht
      exact he'.eventuallyEq_nhds.mono fun t ht => mdifferentiableAt_const.congr_of_eventuallyEq ht
  · filter_upwards [hU, he, (c.continuousAt hx).eventually (isOpen_ne.mem_nhds hv.symm)] with y hy hey hne
    refine ⟨hey, fun t => ⟨?_, fun h => h.symm ▸ hey⟩⟩
    intro ht
    by_cases htU : t ∈ U
    · rw [show g t = c t from ite_eq_left htU] at ht
      exact c.injOn (hsub htU).1 (hsub hy).1 ht
    · rw [show g t = v from ite_eq_right htU] at ht
      exact (hne ht.symm).elim

/-- A separating extension of the distinguished chart, holomorphic near
all images of the central fibre. -/
def incidenceCoordinate (a b : FiniteHolomorphicMap Y X) (x w : X) : X → ℂ :=
  (separating_coordinate w _ ((a.finite_fiber x).image b)).choose

omit [PreconnectedSpace X] [PreconnectedSpace Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [CompactSpace Y] in
theorem incidenceCoordinate_spec (a b : FiniteHolomorphicMap Y X) (x w : X) :
    let g := incidenceCoordinate a b x w
    (∀ y ∈ b '' (a ⁻¹' {x}), ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t) ∧
      ∀ᶠ y in 𝓝 w, g y = chartAt ℂ w y ∧ ∀ t, g t = chartAt ℂ w y ↔ t = y :=
  (separating_coordinate w _ ((a.finite_fiber x).image b)).choose_spec

/-- Characteristic polynomial evaluated at the moving point, expressed in
the parameter chart. The roots retain the local degrees of a. -/
def incidenceProduct (a b : FiniteHolomorphicMap Y X) (A B : Z → X)
    (z : Z) (g : X → ℂ) (t : ℂ) : ℂ :=
  let p := (chartAt ℂ z).symm t
  (((fiberMultiset a (A p)).map (g ∘ b)).map fun w => g (B p) - w).prod

/-- Local intersection along the parametrized branch (A, B).
Use this natural number for a proper intersection. -/
def localIntersectionMultiplicity (a b : FiniteHolomorphicMap Y X)
    (A B : Z → X) (z : Z) : ℕ :=
  analyticOrderNatAt (incidenceProduct a b A B z (incidenceCoordinate a b (A z) (B z)))
    (chartAt ℂ z z)

omit [CompactSpace X] [PreconnectedSpace Y] in
theorem analyticAt_incidenceProduct (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (z : Z)
    {g : X → ℂ}
    (hg : ∀ y ∈ b '' (a ⁻¹' {A z}), ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) g t)
    (hv : AnalyticAt ℂ (fun t => g (B ((chartAt ℂ z).symm t))) (chartAt ℂ z z)) :
    AnalyticAt ℂ (incidenceProduct a b A B z g) (chartAt ℂ z z) := by
  let c := chartAt ℂ z
  let d := chartAt ℂ (A z)
  have hc : z ∈ c.source := mem_chart_source ℂ z
  have hd : A z ∈ d.source := mem_chart_source ℂ (A z)
  have hbg (y) (hy : y ∈ a ⁻¹' {A z}) :
      ∀ᶠ t in 𝓝 y, MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (g ∘ b) t :=
    ((b.holomorphic y).continuousAt.eventually (hg _ ⟨y, hy, rfl⟩)).mono fun t ht =>
      ht.comp t (b.holomorphic t)
  let R : ℂ → Multiset ℂ := fun t => (fiberMultiset a (A (c.symm t))).map (g ∘ b)
  let v : ℂ → ℂ := fun t => g (B (c.symm t))
  have ha : AnalyticAt ℂ (fun t => d (A (c.symm t))) (c z) :=
    analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall hA)
  have hes (j : ℕ) : AnalyticAt ℂ (fun t => (R t).esymm j) (c z) := by
    have h₁ := analyticAt_esymm_map_fiberMultiset (e' := d) a.holomorphic a.not_eventuallyConst
      (chart_mem_maximalAtlas (A z)) hd hbg j
    refine (h₁.comp_of_eq ha (by rw [c.left_inv hc])).congr ?_
    have ht : Tendsto (fun t => A (c.symm t)) (𝓝 (c z)) (𝓝 (A z)) := by
      simpa only [Function.comp_def, c.left_inv hc] using
        (hA.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))).tendsto
    filter_upwards [ht.eventually (d.open_source.mem_nhds hd)] with t ht'
    simp only [comp_apply, d.left_inv ht', R]
  have h := (hv.pow (degree a)).add
    (Finset.analyticAt_fun_sum (Finset.Icc 1 (degree a)) fun j _ =>
      ((analyticAt_const (v := (-1 : ℂ) ^ j)).mul (hes j)).mul (hv.pow (degree a-j)))
  refine h.congr (.of_forall fun t => ?_)
  have ht : (R t).card = degree a := by simp only [R, Multiset.card_map, a.card_fiberMultiset]
  exact (Multiset.prod_map_sub_eq_pow_add_sum_esymm ht (v t)).symm

omit [PreconnectedSpace Y] in
theorem incidenceProduct_germ (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B) (z : Z) :
    let c := chartAt ℂ z
    let F := incidenceProduct a b A B z (incidenceCoordinate a b (A z) (B z))
    AnalyticAt ℂ F (c z) ∧
      ∀ᶠ t in 𝓝 (c z), F t = 0 ↔ ∃ y, a y = A (c.symm t) ∧ b y = B (c.symm t) := by
  classical
  let c := chartAt ℂ z
  have hc : z ∈ c.source := mem_chart_source ℂ z
  obtain ⟨hg, hsep⟩ := incidenceCoordinate_spec a b (A z) (B z)
  have ht : Tendsto (fun t => B (c.symm t)) (𝓝 (c z)) (𝓝 (B z)) := by
    simpa only [Function.comp_def, c.left_inv hc] using
      (hB.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))).tendsto
  refine ⟨analyticAt_incidenceProduct a b (B := B) hA z hg ?_, ?_⟩
  · have hv : AnalyticAt ℂ (fun t => chartAt ℂ (B z) (B (c.symm t))) (c z) :=
      analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall hB)
    exact hv.congr ((ht.eventually hsep).mono fun _ he => he.1.symm)
  · filter_upwards [ht.eventually hsep] with t he
    simp only [incidenceProduct, Multiset.prod_map_sub_eq_zero_iff, Multiset.mem_map,
      mem_fiberMultiset (a.finite_fiber _), localMultiplicity_pos a, and_true, comp_apply]
    change (∃ y, a y = A (c.symm t) ∧ incidenceCoordinate a b (A z) (B z) (b y) =
      incidenceCoordinate a b (A z) (B z) (B (c.symm t))) ↔ _
    simp only [he.1, he.2]
    rfl

omit [PreconnectedSpace Y] in
theorem localIntersectionMultiplicity_spec (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z) :
    (localIntersectionMultiplicity a b A B z : ℕ∞) =
      analyticOrderAt (incidenceProduct a b A B z (incidenceCoordinate a b (A z) (B z)))
        (chartAt ℂ z z) := by
  let c := chartAt ℂ z
  have hc := c.map_source (mem_chart_source ℂ z)
  apply Nat.cast_analyticOrderNatAt
  intro h
  have he := (incidenceProduct_germ a b hA hB z).2
  have hmem : ∀ᶠ t in 𝓝 (c z), t ∈ c '' {t | ∃ y, a y = A t ∧ b y = B t} := by
    filter_upwards [he, analyticOrderAt_eq_top.mp h, c.open_target.mem_nhds hc] with t ht ht0 ht'
    exact ⟨c.symm t, ht.mp ht0, c.right_inv ht'⟩
  exact (infinite_of_mem_nhds (c z) hmem) (hfin.image c)

omit [PreconnectedSpace Y] in
theorem localIntersectionMultiplicity_pos_iff (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z) :
    0 < localIntersectionMultiplicity a b A B z ↔ ∃ y, a y = A z ∧ b y = B z := by
  obtain ⟨han, he⟩ := incidenceProduct_germ a b hA hB z
  rw [Nat.pos_iff_ne_zero, ← Nat.cast_ne_zero (R := ℕ∞),
    localIntersectionMultiplicity_spec a b hA hB hfin z, han.analyticOrderAt_ne_zero,
    he.self_of_nhds, (chartAt ℂ z).left_inv (mem_chart_source ℂ z)]

#print axioms localIntersectionMultiplicity_spec
#print axioms localIntersectionMultiplicity_pos_iff

end
end Paper60.OggPort
