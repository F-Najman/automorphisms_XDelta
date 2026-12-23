import CheckPositiveAtlas
import CheckPositiveMetricPullback

/-! # A common positive pairing on regular differentials

Integrate the real part of the Hermitian product in one fixed atlas.
Evaluation at a frame of places detects every nonzero differential.
For a correspondence, apply the same transfer identity along each of
the two legs and use symmetry on the covering curve.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Cauchy

open AlgebraicCurve KaehlerDifferential Paper60.OggHecke
open P2MW.S_AlgebraicCurve_exists_isUnit_det_evalAt_differentialCoeff.AlgebraicCurve.GeneralPositionProof
open scoped Manifold ContDiff InnerProductSpace

noncomputable section

section Charted

variable {F : Type} [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
  [TopologicalSpace (Place ℂ F)] [ChartedSpace ℂ (Place ℂ F)]
  [IsManifold 𝓘(ℂ) ω (Place ℂ F)] [T2Space (Place ℂ F)] [CompactSpace (Place ℂ F)]
  [MeasurableSpace (Place ℂ F)]
  (hfg : ∃ t : F, Transcendental ℂ t ∧
    FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
  (hF : ∀ t : F, t ≠ 0 → ∀ v : Place ℂ F,
    MeromorphicAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) ∧
    meromorphicOrderAt (v.chartRead t) (extChartAt 𝓘(ℂ) v v) = (v.ord t : WithTop ℤ))

local notation "X" => Place ℂ F
local notation "Reg" => ↥(regularDifferentials ℂ F)

include hfg hF in
/-- The integral defines a positive real bilinear form. -/
theorem exists_positive_pairing_on_atlas (a : Atlas X) :
    ∃ b : Reg →ₗ[ℝ] Reg →ₗ[ℝ] ℝ,
      (∀ u v, b u v = a.integrate chartFactor (differentialProduct u v)) ∧
      (∀ u v, b u v = b v u) ∧ (∀ u, u ≠ 0 → 0 < b u u) := by
  obtain ⟨t, ht, hfd⟩ := id hfg
  let : Algebra.EssFiniteType ℂ F := essFiniteType_of_transcendental_of_finiteDimensional ht hfd
  let : ∀ x : X, x.DCoordGenerates := dCoordGenerates_of_isCurveOver
  have : HasCanonicalDivisor (K := ℂ) (F := F) := hasCanonicalDivisor_of_isCurveOver
  let p : Reg → Reg → X → ℝ := fun u v => differentialProduct u v
  let q := fun u v => a.integrate chartFactor (p u v)
  have hc (u v : Reg) : Good chartFactor (p u v) := good_differentialProduct hfg hF u v
  have hs (u v : Reg) : q u v = q v u :=
    congrArg (a.integrate chartFactor) (differentialProduct_comm (F := F) u v)
  have ha (u v w : Reg) : q (u + v) w = q u w + q v w := by
    have he : p (u + v) w = p u w + p v w := by
      funext x
      change ⟪evalFunctional x (u + v), evalFunctional x w⟫_ℝ = _
      rw [map_add, inner_add_left]
      rfl
    dsimp only [q]
    rw [he, a.integrate_add (hc u w) (hc v w)]
  have hm (c : ℝ) (u v : Reg) : q (c • u) v = c • q u v := by
    have he : p (c • u) v = c • p u v := by
      funext x
      change ⟪((evalFunctional x).restrictScalars ℝ) (c • u), evalFunctional x v⟫_ℝ = _
      rw [map_smul, real_inner_smul_left]
      rfl
    dsimp only [q]
    rw [he, a.integrate_smul c (hc u v), smul_eq_mul]
  let b := LinearMap.mk₂ ℝ q ha hm
    (fun u v w => by rw [hs, ha, hs v u, hs w u])
    (fun c u v => by rw [hs, hm, hs v u])
  refine ⟨b, fun _ _ => rfl, hs, ?_⟩
  intro u hu
  refine a.integrate_pos (hc u u) (fun i _ hz => chartFactor_ne_zero hF i hz)
    (fun _ => real_inner_self_nonneg) ?_
  obtain ⟨f, _⟩ := exists_frame_avoiding hfg ∅
  by_contra hn
  apply hu
  apply f.eval.injective
  ext i
  rw [map_zero, Pi.zero_apply, f.eval_apply]
  by_contra hi
  exact hn ⟨f.point i, real_inner_self_pos.mpr hi⟩

end Charted

/-- One pairing works simultaneously for every finite correspondence of
the curve, under the change of variables formula for chart integrals. -/
theorem hasPositiveCorrespondencePairing (h : AtlasTransfer)
    (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ t : F, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F) :
    HasPositiveCorrespondencePairing F hfg := by
  obtain ⟨top, chart, hman, hcomp, ht2, _, hF⟩ :=
    Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex F hfg
  let : TopologicalSpace (Place ℂ F) := top
  let : ChartedSpace ℂ (Place ℂ F) := chart
  have := hman
  have := hcomp
  have := ht2
  let : MeasurableSpace (Place ℂ F) := borel _
  have : BorelSpace (Place ℂ F) := ⟨rfl⟩
  obtain ⟨a⟩ := Atlas.exists_atlas (Place ℂ F)
  obtain ⟨q, hq, hs, hp⟩ := exists_positive_pairing_on_atlas hfg hF a
  refine ⟨q, hs, hp, ?_⟩
  intro T _ _ _ htg φ ψ hφ hψ hfφ hfψ u v
  obtain ⟨top', chart', hman', hcomp', ht2', _, hT⟩ :=
    Place.exists_chartedSpace_meromorphicOrderAt_evalAt_eq_ord_complex T htg
  let : TopologicalSpace (Place ℂ T) := top'
  let : ChartedSpace ℂ (Place ℂ T) := chart'
  have := hman'
  have := hcomp'
  have := ht2'
  let : MeasurableSpace (Place ℂ T) := borel _
  have : BorelSpace (Place ℂ T) := ⟨rfl⟩
  obtain ⟨b⟩ := Atlas.exists_atlas (Place ℂ T)
  rw [hq, hq]
  exact integrate_adjoint hfg hF hT h a b φ ψ hφ hψ hfφ hfψ u v

#print axioms exists_positive_pairing_on_atlas
#print axioms hasPositiveCorrespondencePairing

end
end Paper60.OggPort.Cauchy
