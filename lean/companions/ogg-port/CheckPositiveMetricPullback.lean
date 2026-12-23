import CheckPositiveMetricSpec
import CheckPositiveSpec

/-! # The real inner product of differential coefficients

In complex coordinates the real part of the Hermitian product transforms
by the squared norm of the derivative. This compensates for the coordinate
denominator in differential trace along a finite map.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Paper60.OggHecke
open P2MW.S_AlgebraicCurve_Differential_correspondence_mem_regularDifferentials.AlgebraicCurve
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

private theorem inner_mul_complex (u v j : ℂ) :
    ⟪u * j, v * j⟫_ℝ = ‖j‖ ^ 2 * ⟪u, v⟫_ℝ := by
  simp only [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
    ← add_mul, norm_mul]
  ring

variable {F : Type} [Field F] [Algebra ℂ F]

local notation "X" => Place ℂ F
local notation "Reg" => ↥(regularDifferentials ℂ F)

/-- Real part of the Hermitian product of the two uniformizer coefficients. -/
def differentialProduct (u v : Ω[F⁄ℂ]) (x : X) : ℝ := ⟪value x u, value x v⟫_ℝ

theorem differentialProduct_comm (u v : Ω[F⁄ℂ]) :
    differentialProduct u v = differentialProduct v u :=
  funext fun _ => real_inner_comm _ _

variable [IsCurveOver ℂ F] [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)]
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  (hF : ∀ t : F, t ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
    meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ))

include hfg hF in
theorem good_differentialProduct (u v : Reg) :
    Good chartFactor (differentialProduct (F := F) u v) := by
  intro i
  have hc := (continuousOn_value_mul_chartFactor hfg hF i u).inner (𝕜 := ℝ)
    (continuousOn_value_mul_chartFactor hfg hF i v)
  apply hc.congr
  intro z _
  dsimp only [density, differentialProduct]
  rw [inner_mul_complex, mul_comm]

variable [CompactSpace (Place ℂ F)] [MeasurableSpace (Place ℂ F)] [BorelSpace (Place ℂ F)]
  {T : Type} [Field T] [Algebra ℂ T] [IsCurveOver ℂ T]
  [TopologicalSpace (Place ℂ T)] [ChartedSpace ℂ (Place ℂ T)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ T)] [T2Space (Place ℂ T)]
  [CompactSpace (Place ℂ T)] [MeasurableSpace (Place ℂ T)] [BorelSpace (Place ℂ T)]
  (hT : ∀ t : T, t ≠ 0 → ∀ v : Place ℂ T,
    MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
    meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ))

attribute [local instance] IsCurveOver.toHasPrincipalDivisors

include hfg hF hT in
/-- The pairing with a differential correspondence is the pairing of the
two pullbacks on the common covering curve. -/
theorem integrate_correspondence (h : AtlasTransfer) (a : Atlas X) (b : Atlas (Place ℂ T))
    (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ) (u v : Reg) :
    a.integrate chartFactor (differentialProduct
      (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfψ u) v) =
    b.integrate chartFactor (differentialProduct
      (Differential.pullbackAlong ψ u) (Differential.pullbackAlong φ v)) := by
  let r := Place.restrictAlong φ hφ
  let J := fun w : Place ℂ T => value w (Differential.pullbackAlong φ (r w).dCoord)
  let A := fun w : Place ℂ T =>
    ⟪value w (Differential.pullbackAlong ψ u) / J w, value (r w) v⟫_ℝ
  obtain ⟨B, hB⟩ := exists_unramified_off hfg φ hφ hfφ
  have hn (w : Place ℂ T) (hw : r w ∉ B) : J w ≠ 0 :=
    (unramified_dCoord hfg φ hφ hfφ (r w) w rfl
      (hB _ hw w (Place.mem_fiberAlong.mpr rfl))).2.2.2
  have hfg' := Differential.CorrespondenceRegular.hfg_along φ hfφ hfg
  have hu := Differential.CorrespondenceRegular.pullbackAlong_mem ψ hψ hfψ hfg u.property
  have hv := Differential.CorrespondenceRegular.pullbackAlong_mem φ hφ hfφ hfg v.property
  refine h a b chartFactor chartFactor r J B (Place.fiberAlong φ hφ)
    (Place.continuous_restrictAlong F T hF hT φ hφ)
    (fun _ _ => Place.mem_fiberAlong)
    (fun i _ hz => chartFactor_ne_zero hF i hz)
    (fun i _ hz => chartFactor_ne_zero hT i hz) hn
    (fun y x _ hz hx => hasDerivAt_chart_restrictAlong hfg hF hT φ hφ hfφ y x hz hx)
    _ _ A (good_differentialProduct hfg hF _ v)
    (good_differentialProduct hfg' hT ⟨_, hu⟩ ⟨_, hv⟩) ?_ ?_
  · intro x hx
    change ⟪value x (Differential.correspondence φ ψ u), value x v⟫_ℝ = _
    rw [value_correspondence_of_unramified hfg φ hφ hfφ ψ hψ hfψ x (hB x hx) u, sum_inner]
    refine Finset.sum_congr rfl fun w hw => ?_
    dsimp only [A, J]
    rw [show r w = x from Place.mem_fiberAlong.mp hw]
  · intro w hw
    dsimp only [A, differentialProduct]
    rw [← inner_mul_complex, div_mul_cancel₀ _ (hn w hw), value_pullback hfg φ hφ hfφ w v]

include hfg hF hT in
theorem integrate_adjoint (h : AtlasTransfer) (a : Atlas X) (b : Atlas (Place ℂ T))
    (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
    (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ) (u v : Reg) :
    a.integrate chartFactor (differentialProduct
      (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfψ u) v) =
    a.integrate chartFactor (differentialProduct u
      (regularDifferentialCorrespondence F T hfg ψ φ hψ hφ hfφ v)) := by
  rw [integrate_correspondence hfg hF hT h a b φ ψ hφ hψ hfφ hfψ u v,
    differentialProduct_comm (u : Ω[F⁄ℂ]),
    integrate_correspondence hfg hF hT h a b ψ φ hψ hφ hfψ hfφ v u, differentialProduct_comm]

#print axioms good_differentialProduct
#print axioms integrate_correspondence
#print axioms integrate_adjoint

#print axioms differentialProduct_comm

end
end Paper60.OggPort.Cauchy
