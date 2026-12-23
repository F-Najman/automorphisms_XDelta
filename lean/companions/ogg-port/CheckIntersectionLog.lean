import CheckIntersectionLocalChange
import TauCeti.Analysis.Contour.Residue.LogDeriv
import Mathlib.Analysis.Calculus.FDeriv.Analytic

/-! # Local logarithmic derivatives of the incidence equation

Keep the two inputs independent before restricting to the diagonal.
Elementary symmetric functions extend holomorphically through the branch
locus and give the two partial logarithmic derivatives without choosing
local branches.
-/

set_option autoImplicit false
set_option maxHeartbeats 300000
namespace Paper60.OggPort
open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology

noncomputable section

/-- Differentiate in a specified direction at the diagonal. -/
def diagonalLogPartial (P : ℂ × ℂ → ℂ) (v : ℂ × ℂ) (t : ℂ) : ℂ :=
  fderiv ℂ P (t, t) v / P (t, t)

theorem diagonalLogPartial_meromorphicAt {P : ℂ × ℂ → ℂ} {z : ℂ}
    (hP : AnalyticAt ℂ P (z, z)) (v : ℂ × ℂ) :
    _root_.MeromorphicAt (diagonalLogPartial P v) z := by
  let e := ContinuousLinearMap.apply ℂ ℂ v
  have hd : AnalyticAt ℂ (fun t => (t, t)) z := analyticAt_id.prod analyticAt_id
  have h₁ : AnalyticAt ℂ (fun t => fderiv ℂ P (t, t)) z :=
    hP.fderiv.comp_of_eq hd rfl
  have h₂ : AnalyticAt ℂ (fun t => fderiv ℂ P (t, t) v) z :=
    (e.analyticAt (fderiv ℂ P (z, z))).comp_of_eq h₁ rfl
  have h₃ : AnalyticAt ℂ (fun t => P (t,t)) z := hP.comp_of_eq hd rfl
  exact h₂.meromorphicAt.div h₃.meromorphicAt

theorem logDeriv_diagonal {P : ℂ × ℂ → ℂ} {t : ℂ} (hP : AnalyticAt ℂ P (t, t)) :
    logDeriv (fun s => P (s, s)) t =
      diagonalLogPartial P (1, 0) t + diagonalLogPartial P (0, 1) t := by
  have he : HasDerivAt (fun s => P (s, s)) (fderiv ℂ P (t, t) (1, 1)) t :=
    hP.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun s => (s,s)) t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_id' t))
  rw [logDeriv_apply, he.deriv, diagonalLogPartial, diagonalLogPartial, ← add_div, ← map_add]
  simp

private theorem logDeriv_prod_sub (R : Multiset ℂ) {v : ℂ → ℂ} {t : ℂ}
    (hv : DifferentiableAt ℂ v t) (hne : v t ∉ R) :
    logDeriv (fun s => (R.map fun w => v s - w).prod) t =
      (R.map fun w => deriv v t / (v t - w)).sum := by
  induction R using Multiset.induction_on with
  | empty => simp [logDeriv_apply]
  | cons a R ih =>
    have hd (M : Multiset ℂ) :
        DifferentiableAt ℂ (fun s => (M.map fun w => v s - w).prod) t := by
      induction M using Multiset.induction_on with
      | empty => simp
      | cons w M ihm =>
        simp only [Multiset.map_cons, Multiset.prod_cons]
        exact (hv.sub_const w).mul ihm
    simp only [Multiset.mem_cons, not_or] at hne
    simp only [Multiset.map_cons, Multiset.prod_cons, Multiset.sum_cons]
    rw [logDeriv_fun_mul (f := fun s => v s - a) t (sub_ne_zero.mpr hne.1)
      (mt Multiset.prod_map_sub_eq_zero_iff.mp hne.2) (hv.sub_const _) (hd R),
      ih hne.2, logDeriv_apply, deriv_sub_const]

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y]


/-- The two variables independently parametrize the first and second
coordinates of the test correspondence. -/
def incidenceEquation (a b : FiniteHolomorphicMap Y X) (A B : Z → X)
    (z : Z) (p : ℂ × ℂ) : ℂ :=
  let c := chartAt ℂ z
  let g := incidenceCoordinate a b (A z) (B z)
  (((fiberMultiset a (A (c.symm p.1))).map (g ∘ b)).map
    fun w => g (B (c.symm p.2)) - w).prod

def incidenceLog (a b : FiniteHolomorphicMap Y X) (A B : Z → X) (z : Z) : ℂ → ℂ :=
  logDeriv (incidenceProduct a b A B z (incidenceCoordinate a b (A z) (B z)))

/-- The Cauchy kernel evaluated along the second test map, summed over
the ramification-weighted fibre of the first projection. -/
def incidenceCauchySum (a b : FiniteHolomorphicMap Y X) (A B : Z → X)
    (z : Z) (t : ℂ) : ℂ :=
  let c := chartAt ℂ z
  let g := incidenceCoordinate a b (A z) (B z)
  let v := fun s => g (B (c.symm s))
  (((fiberMultiset a (A (c.symm t))).map (g ∘ b)).map
    fun w => deriv v t / (v t - w)).sum

variable (a b : FiniteHolomorphicMap Y X) {A B : Z → X}
    (hA : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) A) (hB : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) B)
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) (z : Z)

omit [PreconnectedSpace X] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] [CompactSpace Y] in
include hB in
private theorem analyticAt_incidenceCoordinate_comp :
    let c := chartAt ℂ z
    let g := incidenceCoordinate a b (A z) (B z)
    AnalyticAt ℂ (fun t => g (B (c.symm t))) (c z) := by
  let c := chartAt ℂ z
  have hc : z ∈ c.source := mem_chart_source ℂ z
  have ht : Tendsto (fun t => B (c.symm t)) (𝓝 (c z)) (𝓝 (B z)) := by
    simpa only [Function.comp_def, c.left_inv hc] using
      (hB.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))).tendsto
  have hv : AnalyticAt ℂ (fun t => chartAt ℂ (B z) (B (c.symm t))) (c z) :=
    analyticAt_chartAt_comp_comp_chartAt_symm (.of_forall hB)
  exact hv.congr ((ht.eventually (incidenceCoordinate_spec a b (A z) (B z)).2).mono
    fun _ he => he.1.symm)

include hA hB in
theorem analyticAt_incidenceEquation :
    AnalyticAt ℂ (incidenceEquation a b A B z) (chartAt ℂ z z, chartAt ℂ z z) := by
  let g := incidenceCoordinate a b (A z) (B z)
  have hg := (incidenceCoordinate_spec a b (A z) (B z)).1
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

  have hv : AnalyticAt ℂ (fun p : ℂ × ℂ => v p.2) (c z, c z) :=
    (analyticAt_incidenceCoordinate_comp a b (A := A) hB z).comp_of_eq (analyticAt_snd (p := (c z, c z))) rfl
  have hs (j : ℕ) : AnalyticAt ℂ (fun p : ℂ × ℂ => (R p.1).esymm j) (c z, c z) :=
    (hes j).comp_of_eq (analyticAt_fst (p := (c z, c z))) rfl
  have h := (hv.pow (degree a)).add
    (Finset.analyticAt_fun_sum (Finset.Icc 1 (degree a)) fun j _ =>
      ((analyticAt_const (v := (-1 : ℂ) ^ j)).mul (hs j)).mul (hv.pow (degree a-j)))
  refine h.congr (.of_forall fun p => ?_)
  have ht : (R p.1).card = degree a := by simp only [R, Multiset.card_map, a.card_fiberMultiset]
  exact (Multiset.prod_map_sub_eq_pow_add_sum_esymm ht (v p.2)).symm

include hA hB hfin

private theorem incidenceProduct_order :
    meromorphicOrderAt (incidenceProduct a b A B z (incidenceCoordinate a b (A z) (B z)))
      (chartAt ℂ z z) = ((localIntersectionMultiplicity a b A B z : ℤ) : WithTop ℤ) := by
  rw [(incidenceProduct_germ a b hA hB z).1.meromorphicOrderAt_eq,
    ← localIntersectionMultiplicity_spec a b hA hB hfin z]
  simp

theorem incidenceLog_residue :
    Contour.residue (incidenceLog a b A B z) (chartAt ℂ z z) =
      (localIntersectionMultiplicity a b A B z : ℂ) := by
  simpa only [Int.cast_natCast, incidenceLog] using Contour.residue_logDeriv_eq_meromorphicOrderAt
    (incidenceProduct_germ a b hA hB z).1.meromorphicAt (incidenceProduct_order a b hA hB hfin z)

theorem incidenceLog_principalPart :
    let w := chartAt ℂ z z
    ∃ H : ℂ → ℂ, AnalyticAt ℂ H w ∧ incidenceLog a b A B z =ᶠ[𝓝[≠] w] fun t =>
      (localIntersectionMultiplicity a b A B z : ℂ) * (t - w)⁻¹ + H t := by
  obtain ⟨g, hg, hg₀, he⟩ := Contour.logDeriv_eventuallyEq_principalPart
    (incidenceProduct_germ a b hA hB z).1.meromorphicAt (incidenceProduct_order a b hA hB hfin z)
  exact ⟨logDeriv g, hg.logDeriv hg₀, by simpa only [Int.cast_natCast, incidenceLog] using he⟩

theorem incidenceLog_split :
    let c := chartAt ℂ z
    let P := incidenceEquation a b A B z
    ∀ᶠ t in 𝓝[≠] (c z),
      diagonalLogPartial P (0, 1) t = incidenceCauchySum a b A B z t ∧
      incidenceLog a b A B z t = diagonalLogPartial P (1, 0) t + incidenceCauchySum a b A B z t := by
  let c := chartAt ℂ z
  let P := incidenceEquation a b A B z
  let g := incidenceCoordinate a b (A z) (B z)
  let v := fun t => g (B (c.symm t))
  let R := fun t => (fiberMultiset a (A (c.symm t))).map (g ∘ b)
  have he : ∀ᶠ t in 𝓝[≠] (c z), P (t, t) ≠ 0 := by
    refine (incidenceProduct_germ a b hA hB z).1.eventually_eq_zero_or_eventually_ne_zero.resolve_left ?_
    intro h
    have hh := analyticOrderAt_eq_top.mpr h
    rw [← localIntersectionMultiplicity_spec a b hA hB hfin z] at hh
    simp at hh
  have ht : Tendsto (fun t => (t, t)) (𝓝[≠] (c z)) (𝓝 (c z, c z)) :=
    (tendsto_id.prodMk_nhds tendsto_id).mono_left nhdsWithin_le_nhds
  filter_upwards [he, ht.eventually (analyticAt_incidenceEquation a b hA hB z).eventually_analyticAt,
    (analyticAt_incidenceCoordinate_comp a b (A := A) hB z).eventually_analyticAt.filter_mono
      nhdsWithin_le_nhds] with t hne hp hv
  have h₁ : HasDerivAt (fun s => P (t, s)) (fderiv ℂ P (t, t) (0, 1)) t :=
    hp.differentiableAt.hasFDerivAt.comp_hasDerivAt (f := fun s => (t,s)) t
      ((hasDerivAt_const t t).prodMk (hasDerivAt_id' t))
  have h₂ : diagonalLogPartial P (0, 1) t = incidenceCauchySum a b A B z t := by
    unfold diagonalLogPartial
    rw [← h₁.deriv]
    exact logDeriv_prod_sub (R t) (v := v) hv.differentiableAt
      (mt Multiset.prod_map_sub_eq_zero_iff.mpr hne)
  exact ⟨h₂, (logDeriv_diagonal hp).trans (congrArg (_ + ·) h₂)⟩

#print axioms analyticAt_incidenceEquation
#print axioms incidenceLog_residue
#print axioms incidenceLog_principalPart
#print axioms incidenceLog_split
end
end Paper60.OggPort
