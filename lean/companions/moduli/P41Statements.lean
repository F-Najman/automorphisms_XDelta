import P41Tests
import P41Comparison

/-! Statements frozen against main.tex, Proposition 4.1 and Theorem 5.6. -/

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

/-- The arithmetic automorphism is induced by a projective real normalizer
element, identified through pullback on the compact curve. -/
def Modular (ι : Qbar →ₐ[ℚ] ℂ) (u : CurveAut R) : Prop :=
  ∃ g : Subgroup.normalizer (Analytic.projectiveGroup ΓΔ : Set PSL(2, ℝ)),
    AnalyticAutDescends N Δ ι (Analytic.normalizerAut g) (pull R u)

/-- The literal correspondence identity on the marked curve. -/
def Proposition41 (ℓ : ℕ) [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) : Prop :=
  Tests Δ ℓ → ∀ (u : CurveAut R) (σ : Gal), levelCyclotomicCharacter N κ σ = primeDiamond hg →
    ∀ x : Pt, onPoints R ℓ (Finsupp.single (points R u x) 1) =
      Finsupp.mapDomain (act R σ ∘ points R u ∘ act R σ⁻¹) (onPoints R ℓ (Finsupp.single x 1))

/-- Theorem 5.6 on the geometric curve and on the compact Riemann surface. -/
def Theorem56 : Prop :=
  AdmitsPrime Δ →
    (∀ (ι : Qbar →ₐ[ℚ] ℂ) (u : CurveAut R), Modular R ι u) ∧
    ∀ v : Analytic.Aut ΓΔ, Analytic.IsModular v

end
end Paper60.Criterion
