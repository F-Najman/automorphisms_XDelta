import CheckPositiveSpec
import CheckPositivePeriod
import CheckPositiveDual
import CheckPositiveDualAut

/-! # Simultaneous adjoints on the complex Picard group

The Abel–Jacobi description and the positive form on differentials are
chosen once. This gives a common realization for the Hecke correspondence
and every graph of an automorphism.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1300000
set_option synthInstance.maxHeartbeats 200000

namespace Paper60.OggHecke
open AlgebraicCurve
open scoped Matrix TensorProduct

noncomputable section

variable (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ t : F, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F)
    (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [Algebra ℤ_[p] k] (τ : k ≃+* ℂ)

local notation "J" => Pic0 ℂ F
local notation "W" => k ⊗[ℤ_[p]] TateModule p J
local notation "R" => fun u : AddMonoid.End J => (TateModule.rep p J (AddMonoid.End J) u).baseChange k

/-- Transposition of the maps defining a correspondence, and inversion
of an automorphism, both give the conjugate transpose on matrices. -/
theorem exists_positive_picard_rep (hpair : HasPositiveCorrespondencePairing F hfg) :
    ∃ (m : ℕ) (ρ : Module.End k W →+* Matrix (Fin m) (Fin m) ℂ),
      (∀ f, (ρ f).trace = τ (LinearMap.trace k W f)) ∧
      (∀ (T : Type) [Field T] [Algebra ℂ T] [IsCurveOver ℂ T] [HasPrincipalDivisors ℂ T]
        (_htg : ∃ t : T, Transcendental ℂ t ∧
          FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set T)) T)
        (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
        (hIφ : FundamentalIdentityAlong ℂ φ hφ) (hIψ : FundamentalIdentityAlong ℂ ψ hψ)
        (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ)
        (hNφ : NormFormulaAlong ℂ φ hfφ) (hNψ : NormFormulaAlong ℂ ψ hfψ),
        (ρ (R (Pic0.correspondence φ ψ hφ hψ hIφ hfψ hNψ)))ᴴ =
          ρ (R (Pic0.correspondence ψ φ hψ hφ hIψ hfφ hNφ))) ∧
      ∀ U : F ≃ₐ[ℂ] F, (ρ (R (DistribSMul.toAddMonoidHom J U)))ᴴ =
        ρ (R (DistribSMul.toAddMonoidHom J U⁻¹)) := by
  obtain ⟨h, hs, hp, ha⟩ := hpair
  obtain ⟨n, b, L, q, hd, hspan, hq, hker, hmat⟩ := exists_picard_periodMatrices F hfg
  obtain ⟨g, hsym, hpos, hadj⟩ := exists_positive_period_pairing _ b h hs hp
  obtain ⟨m, ρ, htr, hrep⟩ := exists_positive_period_rep L hspan q hq hker g hsym hpos p k τ
  let V (d : Module.End ℂ ↥(regularDifferentials ℂ F)) :=
    (Matrix.vecMulLinear (LinearMap.toMatrix b b d)).restrictScalars ℝ
  have hc (T : Type) [Field T] [Algebra ℂ T] [IsCurveOver ℂ T] [HasPrincipalDivisors ℂ T]
      (htg : ∃ t : T, Transcendental ℂ t ∧
        FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set T)) T)
      (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
      (hIφ : FundamentalIdentityAlong ℂ φ hφ) (hIψ : FundamentalIdentityAlong ℂ ψ hψ)
      (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ)
      (hNφ : NormFormulaAlong ℂ φ hfφ) (hNψ : NormFormulaAlong ℂ ψ hfψ) :
      (ρ (R (Pic0.correspondence φ ψ hφ hψ hIφ hfψ hNψ)))ᴴ =
        ρ (R (Pic0.correspondence ψ φ hψ hφ hIψ hfφ hNφ)) :=
    hrep _ _ (V (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfψ))
      (V (regularDifferentialCorrespondence F T hfg ψ φ hψ hφ hfφ))
      (hmat T φ ψ hφ hψ hIφ hfψ hNψ) (hmat T ψ φ hψ hφ hIψ hfφ hNφ)
      (hadj _ _ (ha T htg φ ψ hφ hψ hfφ hfψ))
  refine ⟨m, ρ, htr, hc, ?_⟩
  intro U
  have : HasPrincipalDivisors ℂ F :=
    P2MW.S_ModularCurve_heckeDiamondInputsHAll.A2HDIH.hasPrincipalDivisors_of_exists hfg
  obtain ⟨φ, ψ, hφ, hψ, hIφ, hIψ, hfφ, hfψ, hNφ, hNψ, he⟩ :=
    exists_picard_aut_correspondence F U
  have h₁ : Pic0.correspondence φ ψ hφ hψ hIφ hfψ hNψ =
      DistribSMul.toAddMonoidHom J U := AddMonoidHom.ext fun x => (he x).1
  have h₂ : Pic0.correspondence ψ φ hψ hφ hIψ hfφ hNφ =
      DistribSMul.toAddMonoidHom J U⁻¹ := AddMonoidHom.ext fun x => (he x).2
  rw [← h₁, ← h₂]
  exact hc F hfg φ ψ hφ hψ hIφ hIψ hfφ hfψ hNφ hNψ

#print axioms exists_positive_picard_rep

end
end Paper60.OggHecke
