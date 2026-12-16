import CheckIntersectionLogError
import CheckIntersectionResidue

/-! # Two local kernel expansions give the global incidence formula

On each fibre subtract the elementary Cauchy term from the kernel.
Multiplication by the parameter difference clears a possible simple pole.
The trace of the resulting holomorphic family is holomorphic, and its
divided difference supplies the regular part of the expansion.
-/

set_option autoImplicit false
set_option maxHeartbeats 850000
namespace Paper60.OggPort.Cauchy
open Function Set Filter IsManifold TauCeti TauCeti.RiemannSurface
open scoped Manifold Topology
noncomputable section

variable {X Y Z : Type*}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  [TopologicalSpace Z] [ChartedSpace ℂ Z] [IsManifold 𝓘(ℂ) 1 Z]
  [CompactSpace X] [PreconnectedSpace X] [CompactSpace Y]

/-- A form given locally by a fibre sum. The numerator of the correction
may vary holomorphically on the sheets. Its central trace is the residue
correction, including the multiplicities of ramified points. -/
def HasKernelExpansion (a b : FiniteHolomorphicMap Y X) (A B : FiniteHolomorphicMap Z X)
    (ω : OneForm Z) (R : Z →₀ ℂ) : Prop :=
  ∀ z, let c := chartAt ℂ z
    let w := c z
    let g := incidenceCoordinate a b (A z) (B z)
    let v := fun s => g (B (c.symm s))
    ∃ K H : ℂ → Y → ℂ,
      ω.coeff c =ᶠ[𝓝[≠] w] (fun t => ((fiberMultiset a (A (c.symm t))).map (K t)).sum) ∧
      R z = ((fiberMultiset a (A z)).map (H w)).sum ∧
      ∀ q, a q = A z →
        AnalyticAt ℂ (fun p : ℂ × ℂ => H p.1 ((chartAt ℂ q).symm p.2)) (w,chartAt ℂ q q) ∧
        ∀ᶠ p : ℂ × Y in 𝓝 (w,q), p.1 ≠ w → a p.2 = A (c.symm p.1) →
          K p.1 p.2 = deriv v p.1 / (v p.1 - g (b p.2)) + (p.1-w)⁻¹ * H p.1 p.2

theorem HasKernelExpansion.local_eq {a b : FiniteHolomorphicMap Y X}
    {A B : FiniteHolomorphicMap Z X} {ω : OneForm Z} {R : Z →₀ ℂ}
    (h : HasKernelExpansion a b A B ω R) (z : Z) :
    let w := chartAt ℂ z z
    ∃ E : ℂ → ℂ, AnalyticAt ℂ E w ∧ ω.coeff (chartAt ℂ z) =ᶠ[𝓝[≠] w] fun t =>
      incidenceCauchySum a b A B z t + R z * (t - w)⁻¹ + E t := by
  let c := chartAt ℂ z
  let w := c z
  let D := fun s => A (c.symm s)
  let g := incidenceCoordinate a b (A z) (B z)
  let v := fun s => g (B (c.symm s))
  let C := fun t q => deriv v t / (v t - g (b q))
  have hc := mem_chart_source ℂ z
  have ht : ContinuousAt D w :=
    A.holomorphic.continuous.continuousAt.comp (c.symm.continuousAt (c.map_source hc))
  have hd : D w = A z := congrArg A (c.left_inv hc)
  obtain ⟨K,H,hK,hR,hq⟩ := h z
  let T := fun t => ((fiberMultiset a (D t)).map (H t)).sum
  have hT : AnalyticAt ℂ T w := analyticAt_fiberSum_param a A z H (fun q hy => (hq q hy).1)
  have he : T w = R z := by simp only [T,hd,hR,w,c]
  have hu : ∀ᶠ t in 𝓝 w, ∀ q, a q = D t →
      t ≠ w → a q = D t → K t q = C t q + (t-w)⁻¹ * H t q :=
    eventually_all_fibre a ht (P := fun t q => t ≠ w → a q = D t →
      K t q = C t q + (t-w)⁻¹ * H t q) (fun q hy => (hq q (hy.trans hd)).2)
  refine ⟨dslope T w, hT.dslope w, ?_⟩
  filter_upwards [hK, eventually_mem_nhdsWithin, hu.filter_mono nhdsWithin_le_nhds]
    with t ht' hne hu'
  have hm : (fiberMultiset a (D t)).map (K t) =
      (fiberMultiset a (D t)).map (fun q => C t q + (t-w)⁻¹ * H t q) := by
    apply Multiset.map_congr rfl
    intro q hy
    have hy' := ((mem_fiberMultiset (a.finite_fiber _)).mp hy).1
    exact hu' q hy' hne hy'
  rw [ht']
  change ((fiberMultiset a (D t)).map (K t)).sum =
    incidenceCauchySum a b A B z t + R z * (t-w)⁻¹ + dslope T w t
  rw [hm, Multiset.sum_map_add, Multiset.sum_map_mul_left, dslope_of_ne _ hne,
    slope_def_module, smul_eq_mul, he]
  simp only [incidenceCauchySum, Multiset.map_map, comp_def, T, C, v, g, D, w, c]
  ring

theorem HasKernelExpansion.add {a b A B : FiniteHolomorphicMap Y X}
    {ω ω' : OneForm Y} {R R' : Y →₀ ℂ}
    (h : HasKernelExpansion a b A B ω R)
    (h' : HasKernelExpansion b a B A ω' R')
    (hfin : {t | ∃ y, a y = A t ∧ b y = B t}.Finite) :
    HasIncidenceExpansion a b A B (ω + ω') (R + R') := by
  intro z
  let w := chartAt ℂ z z
  let P := incidenceEquation a b A B z
  let Q := incidenceEquation b a B A z
  have hm : _root_.MeromorphicAt (diagonalLogPartial P (1,0) - diagonalLogPartial Q (0,1)) w :=
    (diagonalLogPartial_meromorphicAt (analyticAt_incidenceEquation a b A.holomorphic B.holomorphic z)
      _).sub (diagonalLogPartial_meromorphicAt (analyticAt_incidenceEquation b a B.holomorphic
        A.holomorphic z) _)
  obtain ⟨F,hF,he⟩ := hm.meromorphicOrderAt_nonneg_iff.mp
    (incidenceEquation_partial_order_nonneg a b A B hfin z)
  have hr : {t | ∃ y, b y = B t ∧ a y = A t}.Finite :=
    hfin.subset fun _ ⟨y,hb,ha⟩ => ⟨y,ha,hb⟩
  obtain ⟨E,hE,h₁⟩ := h.local_eq z
  obtain ⟨G,hG,h₂⟩ := h'.local_eq z
  refine ⟨E + G - F, (hE.add hG).sub hF, ?_⟩
  filter_upwards [h₁,h₂,he,incidenceLog_split a b A.holomorphic B.holomorphic hfin z,
    incidenceLog_split b a B.holomorphic A.holomorphic hr z] with t ht ht' hf hp hq
  simp only [OneForm.coeff_add, Pi.add_apply, Pi.sub_apply, Finsupp.add_apply, ht, ht',
    hp.2, ← hf, P, Q, hq.1]
  ring

#print axioms HasKernelExpansion.local_eq
#print axioms HasKernelExpansion.add
end
end Paper60.OggPort.Cauchy
