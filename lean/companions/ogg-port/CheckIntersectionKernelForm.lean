import CheckIntersectionDerivative
import CheckIntersectionCauchyValues
import CheckIntersectionLogKernel

/-! # The Cauchy differential along a correspondence

Evaluate the normalized third-kind differential in the target variable
and pull it back along B. Its moving poles form the multiset b(a⁻¹(A z)).
This defines a global one-form, with no assertion of regularity at a pole.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1400000

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Filter IsManifold TauCeti.RiemannSurface
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open scoped Manifold Topology

noncomputable section

variable {X Y : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X] [T2Space X]
  [CompactSpace X] [ConnectedSpace X]
  [TopologicalSpace Y] [ChartedSpace ℂ Y] [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y]
  {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [HasCanonicalDivisor (K := ℂ) (F := F)] {n : ℕ} (f : Frame ℂ F n)
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  (e : MeromorphicFunction X ≃ₐ[ℂ] F)
  (a b A B : FiniteHolomorphicMap Y X) (o : X)

local notation "E" => analyticToNativePlaceEquiv e

def kernelForm : OneForm Y := fun z =>
  let x := E (B z)
  let t := fun y => (E (B y)).evalAt x.dCoordFn
  ((fiberMultiset a (A z)).map (fun q =>
    value x (f.kernel hfg (E o) (E (b q))))).sum • mvfderiv 𝓘(ℂ) t z

/-- The contribution of a single sheet in a source chart. -/
def sheetCoeff (c : OpenPartialHomeomorph Y ℂ) (t : ℂ) (q : Y) : ℂ :=
  let x := E (B (c.symm t))
  value x (f.kernel hfg (E o) (E (b q))) *
    deriv (fun s => (E (B (c.symm s))).evalAt x.dCoordFn) t

omit [T2Space Y] in
theorem coeff_kernelForm (z : Y) :
    let c := chartAt ℂ z
    (kernelForm f hfg e a b A B o).coeff c =ᶠ[𝓝 (c z)] fun t =>
      ((fiberMultiset a (A (c.symm t))).map (sheetCoeff f hfg e b B o c t)).sum := by
  let c := chartAt ℂ z
  have hc : c z ∈ c.target := c.map_source (mem_chart_source ℂ z)
  filter_upwards [c.open_target.mem_nhds hc] with t ht
  let x := E (B (c.symm t))
  let r := fun y => (E (B y)).evalAt x.dCoordFn
  have he := OneForm.coeff_mvfderiv (f := r) (chart_mem_maximalAtlas z) ht
  rw [OneForm.coeff] at he ⊢
  simp only [kernelForm, smul_apply, smul_eq_mul]
  change _ = ((fiberMultiset a (A (c.symm t))).map (fun q =>
    value x (f.kernel hfg (E o) (E (b q))) * deriv (r ∘ c.symm) t)).sum
  rw [Multiset.sum_map_mul_right]
  exact congrArg (fun d => ((fiberMultiset a (A (c.symm t))).map (fun q =>
    value x (f.kernel hfg (E o) (E (b q))))).sum * d) he

omit [IsManifold 𝓘(ℂ) 1 Y] [T2Space Y] in
/-- In a uniformizing parameter r at the evaluation point the single
sheet contributes the kernel coefficient times the derivative of r ∘ B. -/
theorem sheetCoeff_eq (c : OpenPartialHomeomorph Y ℂ) (hc : c ∈ maximalAtlas 𝓘(ℂ) 1 Y)
    {t : ℂ} (ht : t ∈ c.target) (q : Y) {r : F} {d : ℂ}
    (ho : ∀ i, f.point i ≠ E o) (hv : ∀ i, f.point i ≠ E (b q))
    (hxo : B (c.symm t) ≠ o) (hxv : B (c.symm t) ≠ b q)
    (hr : (E (B (c.symm t))).ord (r - algebraMap ℂ F d) = 1) :
    sheetCoeff f hfg e b B o c t q =
      f.coeff hfg (E o) r (E (B (c.symm t))) (E (b q)) *
        deriv (fun s => (E (B (c.symm s))).evalAt r) t := by
  let p := fun s => B (c.symm s)
  let x := E (p t)
  have hp : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) p t :=
    (B.holomorphic _).comp t (mdifferentiableAt_symm_of_mem_maximalAtlas hc ht)
  let u := fun y => (E y).evalAt x.dCoordFn
  have hu : MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) u (p t) := by
    have hc' := mem_chart_source ℂ (p t)
    have hu' := TauCeti.mdifferentiableAt_of_differentiableAt_comp_symm (g := u)
      (chart_mem_maximalAtlas (p t)) ((chartAt ℂ (p t)).map_source hc')
      (native_coord_simple e (p t)).1.differentiableAt
    rwa [(chartAt ℂ (p t)).left_inv hc'] at hu'
  have hd : DifferentiableAt ℂ (u ∘ p) t := mdifferentiableAt_iff_differentiableAt.mp
    (hu.comp t hp)
  have hmem : r ∈ x.toValuationSubring := by
    have hm := mem_of_ord_nonneg x (f := r - algebraMap ℂ F d) (hr.ge.trans' (by norm_num))
    simpa using add_mem hm (x.algebraMap_mem' d)
  have hd' := (native_hasDerivAt_of_coord hfg e hp.continuousAt rfl hd.hasDerivAt hmem).deriv
  have he := (value_D_of_simple_zero hfg hr).2
  rw [map_sub, Derivation.map_algebraMap, sub_zero] at he
  dsimp only [sheetCoeff]
  rw [f.value_kernel hfg ho hv ((E).injective.ne hxo) ((E).injective.ne hxv) hr, hd', he]
  change (_ * _) * deriv (u ∘ p) t = _
  ring

#print axioms coeff_kernelForm
#print axioms sheetCoeff_eq

end
end Paper60.OggPort.Cauchy
