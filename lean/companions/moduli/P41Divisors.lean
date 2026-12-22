import P41Statements

/-! Proposition 4.1 on the rational curve. The operators agree on all
integral divisors under realization in the compact Riemann surface. -/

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

open TauCeti.AlgebraicGeometry
variable {ℓ : ℕ} [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N)

private theorem free_ext {I J : Type*} (f g : (I →₀ ℤ) →+ (J →₀ ℤ))
    (h : ∀ i, f (Finsupp.single i 1) = g (Finsupp.single i 1)) (A : I →₀ ℤ) :
    f A = g A := by
  induction A using Finsupp.induction_linear with
  | zero => rw [map_zero, map_zero]
  | add A B hA hB => rw [map_add, map_add, hA, hB]
  | single i n =>
    have he : Finsupp.single i n = n • (Finsupp.single i (1 : ℤ)) := by
      rw [Finsupp.smul_single, zsmul_eq_mul, mul_one, Int.cast_id]
    rw [he, map_zsmul, map_zsmul, h]

variable (ι : Qbar →ₐ[ℚ] ℂ)

theorem onPoints_analytic_all (x : Pt) :
    (onPoints R ℓ (Finsupp.single x 1)).mapDomain (Weighted.realize ι R) =
      markedAnalyticHeckePointDivisor N Δ ℓ hg (Weighted.realize ι R x) := by
  obtain ⟨P,rfl⟩ := R.points.surjective x
  have he : Weighted.realize ι R ∘ R.points = arithmeticPoint N Δ ι := by
    funext P
    simp [Weighted.realize]
  rw [onPoints_single, ← Finsupp.mapDomain_comp, he, native_analytic_all ι hg,
    ← he, Function.comp_apply]

/-- Comparison with the marked positive-diamond convention on all divisors. -/
theorem analytic_divisors (A : Pt →₀ ℤ) :
    (onPoints R ℓ A).mapDomain (Weighted.realize ι R) =
      markedAnalyticHeckeDivisorOperator N Δ ℓ hg (A.mapDomain (Weighted.realize ι R)) := by
  refine free_ext ((Finsupp.mapDomain.addMonoidHom (Weighted.realize ι R)).comp (onPoints R ℓ))
    ((markedAnalyticHeckeDivisorOperator N Δ ℓ hg).comp
      (Finsupp.mapDomain.addMonoidHom (Weighted.realize ι R))) ?_ A
  intro x
  change Finsupp.mapDomain _ _ = markedAnalyticHeckeDivisorOperator N Δ ℓ hg (Finsupp.mapDomain _ _)
  rw [Finsupp.mapDomain_single, onPoints_analytic_all R hg ι]
  exact (markedAnalyticHeckeDivisorOperator_ofPoint N Δ ℓ hg (Weighted.realize ι R x)).symm

variable (hs : (-1 : (ZMod N)ˣ) ∈ Δ)

include hs in
/-- Proposition 4.1. The equality holds for all lifts and all geometric
points, with the automorphism acting on the points of the marked model. -/
theorem proposition41 (h : Tests Δ ℓ) (u : CurveAut R) :
    Correspondence R ℓ hg (points R u) := by
  let i : Qbar →ₐ[ℚ] ℂ := IsAlgClosed.lift
  obtain ⟨v,hv,he⟩ := analytic41 hg hs i κ h (pull R u)
  rw [points_pull, correspondence_iff]
  exact fun σ hσ => step_of_marked i hg hv (he σ hσ)

include hs in
theorem proposition41_statement : Proposition41 R ℓ hg :=
  proposition41 R hg hs

/-- Linearity upgrades a pointwise correspondence identity to the
intertwining identity on the whole group of divisors. -/
theorem on_divisors {u : CurveAut R} (h : Correspondence R ℓ hg (points R u))
    (σ : Gal) (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (A : Pt →₀ ℤ) :
    onPoints R ℓ (A.mapDomain (points R u)) =
      (onPoints R ℓ A).mapDomain (points R (conjugate R σ u)) := by
  rw [conjugate_points]
  refine free_ext ((onPoints R ℓ).comp (Finsupp.mapDomain.addMonoidHom (points R u)))
    ((Finsupp.mapDomain.addMonoidHom (act R σ ∘ points R u ∘ act R σ⁻¹)).comp (onPoints R ℓ)) ?_ A
  intro x
  change onPoints R ℓ (Finsupp.mapDomain _ _) = Finsupp.mapDomain _ _
  rw [Finsupp.mapDomain_single]
  exact h σ hσ x

include hs in
theorem proposition41_divisors (h : Tests Δ ℓ) (u : CurveAut R) (σ : Gal)
    (hσ : levelCyclotomicCharacter N κ σ = primeDiamond hg) (A : Pt →₀ ℤ) :
    onPoints R ℓ (A.mapDomain (points R u)) =
      (onPoints R ℓ A).mapDomain (points R (conjugate R σ u)) :=
  on_divisors R hg (proposition41 R hg hs h u) σ hσ A

end
end Paper60.Criterion
