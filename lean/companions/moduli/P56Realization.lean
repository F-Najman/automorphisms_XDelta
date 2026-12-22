import P41Divisors

/-! Theorem 5.6. An automorphism of the base change acts on the geometric
points via the compact analytic automorphism with the same pullback. -/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.Criterion

open Paper60.OggPort Paper60.OggHecke Paper60.Hecke Paper60.GonalityBridge
open AlgebraicCurve ModularCurve Paper60.Arithmetic Paper60.Weighted
open Paper60.OneCorrespondence Paper60.SectionThree
open TauCeti.RiemannSurface
open scoped MatrixGroups Manifold Classical

noncomputable section

local notation "Qbar" => AlgebraicClosure ℚ
local notation "Gal" => (Qbar ≃ₐ[ℚ] Qbar)

variable {N : ℕ} [NeZero N] {Δ : Subgroup (ZMod N)ˣ}
    {κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar}

local notation "ΓΔ" => gammaDelta N Δ
local notation "X" => Analytic.Curve ΓΔ
local notation "Fa" => xHFunctionFieldBar N Δ
local notation "Ga" => (Fa ≃ₐ[Qbar] Fa)
local instance : CompactSpace X :=
  (gammaDelta N Δ).isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

open NeronModelInfra
variable (R : RationalCurve N Δ κ)
local notation "Pt" => SchemeHomOver Arithmetic.base R.model.toBase

variable (ι : Qbar →ₐ[ℚ] ℂ)
local notation "r" => Weighted.realize ι R
local notation "Nor" => Subgroup.normalizer (Analytic.projectiveGroup ΓΔ : Set PSL(2, ℝ))

theorem modular_iff_fourier (u : CurveAut R) :
    Modular R ι u ↔ IsFourierModular N Δ ι (pull R u)⁻¹ := by
  unfold IsFourierModular
  rw [inv_inv]
  constructor
  · rintro ⟨g,hg⟩
    exact ⟨_,hg,Analytic.normalizerAut_isModular g⟩
  · rintro ⟨v,hv,g,rfl⟩
    exact ⟨g,hv⟩

theorem points_descend {u : CurveAut R} {v : Analytic.Aut ΓΔ}
    (hv : AnalyticAutDescends N Δ ι v (pull R u)) (x : Pt) :
    r (points R u x) = v (r x) := by
  rw [points_pull]
  obtain ⟨P,rfl⟩ := R.points.surjective x
  rw [action_points]
  simpa only [Weighted.realize, Function.comp_apply, Equiv.symm_apply_apply]
    using point_push ι hv P

/-- Comparison from geometric curve automorphisms to all complex
automorphisms. The inverse converts pullback to the covariant convention. -/
def analyticEquiv (hgen : 2 ≤ Analytic.genus ΓΔ) : CurveAut R ≃ Analytic.Aut ΓΔ :=
  (pullEquiv R).trans ((Equiv.inv _).trans (fourierAutEquiv N Δ ι hgen).toEquiv)

variable (hgen : 2 ≤ Analytic.genus (gammaDelta N Δ))

include hgen in
theorem analyticEquiv_descends (u : CurveAut R) :
    AnalyticAutDescends N Δ ι (analyticEquiv R ι hgen u) (pull R u) := by
  have hd := fourierAutEquiv_descends N Δ ι hgen (pull R u)⁻¹
  rw [inv_inv] at hd
  exact hd

include hgen in
theorem analyticEquiv_points (u : CurveAut R) (x : Pt) :
    r (points R u x) = analyticEquiv R ι hgen u (r x) :=
  points_descend R ι (analyticEquiv_descends R ι hgen u) x

include hgen in
theorem descends_iff_points (u : CurveAut R) (v : Analytic.Aut ΓΔ) :
    AnalyticAutDescends N Δ ι v (pull R u) ↔ ∀ x : Pt, r (points R u x) = v (r x) := by
  refine ⟨fun hv => points_descend R ι hv, fun he => ?_⟩
  obtain ⟨w,rfl⟩ := (analyticEquiv R ι hgen).surjective v
  have eq : u = w := by
    apply points_injective R
    funext x
    exact Weighted.realize_injective ι R ((he x).trans (analyticEquiv_points R ι hgen w x).symm)
  rw [eq]
  exact analyticEquiv_descends R ι hgen w

include hgen in
theorem modular_iff_points (u : CurveAut R) :
    Modular R ι u ↔ ∃ g : Nor, ∀ x : Pt, r (points R u x) = Analytic.normalizerAut g (r x) :=
  exists_congr fun _ => descends_iff_points R ι hgen u _

end
end Paper60.Criterion
