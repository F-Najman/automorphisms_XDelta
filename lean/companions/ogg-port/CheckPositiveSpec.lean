import CheckIntersectionDifferential

/-! # The pairing on regular differentials required for Proposition 4.1(b) -/

set_option autoImplicit false
namespace Paper60.OggHecke
open AlgebraicCurve

/-- One positive real form for all finite correspondences, with adjunction
given by interchanging the two maps from the covering curve. -/
def HasPositiveCorrespondencePairing (F : Type) [Field F] [Algebra ℂ F] [IsCurveOver ℂ F]
    (hfg : ∃ t : F, Transcendental ℂ t ∧
      FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set F)) F) : Prop :=
  ∃ h : ↥(regularDifferentials ℂ F) →ₗ[ℝ] ↥(regularDifferentials ℂ F) →ₗ[ℝ] ℝ,
    (∀ x y, h x y = h y x) ∧ (∀ x, x ≠ 0 → 0 < h x x) ∧
    ∀ (T : Type) [Field T] [Algebra ℂ T] [IsCurveOver ℂ T]
      (_htg : ∃ t : T, Transcendental ℂ t ∧
        FiniteDimensional (IntermediateField.adjoin ℂ ({t} : Set T)) T)
      (φ ψ : F →ₐ[ℂ] T) (hφ : φ.toRingHom.IsIntegral) (hψ : ψ.toRingHom.IsIntegral)
      (hfφ : FiniteAlong ℂ φ) (hfψ : FiniteAlong ℂ ψ) (x y : ↥(regularDifferentials ℂ F)),
      h (regularDifferentialCorrespondence F T hfg φ ψ hφ hψ hfψ x) y =
        h x (regularDifferentialCorrespondence F T hfg ψ φ hψ hφ hfφ y)

end Paper60.OggHecke
