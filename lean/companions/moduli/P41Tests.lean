import P41Genus
import Paper60Sections
import CheckScanTotal
import CheckPositiveProposition

/-! The three numerical alternatives in the order of Proposition 4.1.
Only (a) and (c) require the small CM hypothesis. -/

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

open Paper60.CMComparison Paper60.SectionSeven AlgebraicGeometry
open TauCeti

/-- Inputs in eigenbasis notation, with the dimension of the CM factor. -/
def Alternatives (Δ : Subgroup (ZMod N)ˣ) (ℓ gCM : ℕ) (S Scm Sncm : ℝ) : Prop :=
  (2 * gCM < Analytic.genus (gammaDelta N Δ) - 1 ∧ ((ℓ : ℝ) + 1)^2 < S) ∨
  ((ℓ : ℝ) + 1)^2 < Sncm - Scm ∨
  (2 * gCM < Analytic.genus (gammaDelta N Δ) - 1 ∧
    2 * (ℓ + 1) < gonality ℂ (MeromorphicFunction (Analytic.Curve (gammaDelta N Δ))))

/-- Canonical sums, indexed by primitive eigenforms with all allowed old copies. -/
def Tests (Δ : Subgroup (ZMod N)ˣ) (ℓ : ℕ) : Prop :=
  Alternatives Δ ℓ (Module.finrank ℂ (cmSubspaceDelta N Δ))
    (classicalCMNorm Δ ℓ + classicalNonCMNorm Δ ℓ)
    (classicalCMNorm Δ ℓ) (classicalNonCMNorm Δ ℓ)

/-- A single good prime satisfying any of the three alternatives. -/
def AdmitsPrime (Δ : Subgroup (ZMod N)ˣ) : Prop :=
  ∃ ℓ : ℕ, ℓ.Prime ∧ ¬ ℓ ∣ N ∧ Tests Δ ℓ

variable {ℓ : ℕ}

theorem tests_geometric (I : PicModel ↥(xHFunctionFieldBar N Δ)) (A : CMOperator Δ)
    (C : Factor I.fourier A.op) (g : ℕ) [SmoothOfRelativeDimension g C.b] :
    Tests Δ ℓ ↔ Alternatives Δ ℓ g (classicalCMNorm Δ ℓ + classicalNonCMNorm Δ ℓ)
      (classicalCMNorm Δ ℓ) (classicalNonCMNorm Δ ℓ) := by
  have he := geometric_dimension Δ C.law (C.realization A.image_eq) C.comm C.abelian g
  unfold Tests
  rw [he]

variable [Fact ℓ.Prime] (hg : ¬ ℓ ∣ N) (hs : (-1 : (ZMod N)ˣ) ∈ Δ)

include hg in
theorem Tests.genus (h : Tests Δ ℓ) : 2 ≤ Analytic.genus ΓΔ := by
  rcases h with ⟨hb, _⟩ | hd | ⟨hb, _⟩
  · omega
  · exact genus_of_difference Δ ℓ hg hd
  · omega

theorem AdmitsPrime.genus (h : AdmitsPrime Δ) : 2 ≤ Analytic.genus ΓΔ := by
  obtain ⟨m, hm, hg, ht⟩ := h
  let : Fact m.Prime := ⟨hm⟩
  exact ht.genus hg

include hs in
theorem analytic41 (ι : Qbar →ₐ[ℚ] ℂ) (κ : CyclotomicField N ℚ →ₐ[ℚ] Qbar)
    (h : Tests Δ ℓ) (a : Ga) :
    ∃ u : Analytic.Aut ΓΔ, AnalyticAutDescends N Δ ι u a ∧
      ∀ σ : Gal, levelCyclotomicCharacter N κ σ = primeDiamond hg →
        MarkedHeckeIdentity N Δ ℓ hg ι κ σ u a := by
  apply Paper60.OggPort.proposition41 Δ ℓ hg ι κ hs _ a
  rw [← classicalNorms_sum Δ ℓ hg, add_comm (classicalNonCMNorm Δ ℓ)]
  rcases h with ⟨hb, hS⟩ | hd | ⟨hb, hgon⟩
  · exact .inl ⟨by omega, hS⟩
  · exact .inr (.inl hd)
  · exact .inr (.inr ⟨by omega, hgon⟩)

end
end Paper60.Criterion
