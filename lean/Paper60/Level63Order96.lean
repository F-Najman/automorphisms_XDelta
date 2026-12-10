import Paper60.Level63QuotientInvariant
import Paper60.Level63PassportUpper
import Paper60.Level63PencilSquares
import Paper60.Level63SexticPacked

/-! The exact mathematical upper bound on the actual compact modular curve,
through the degree-six invariant pencil and the marked-place obstructions. -/

namespace Paper60.Level63

open TauCeti QuotientPencil CanonicalOrbit CanonicalGenerators
open scoped Paper60.Level63

noncomputable section

/-- The arithmetic bounds on the signed packed coefficients certify the
complete Galois quotient by the 96 pencil-preserving words. -/
theorem parameter_quotient_of_packedRemainderBounds
    (h : ∀ g i : Fin 2, Tower.PackedRemainderBounds g i) :
    Module.finrank pencilField CoverField = 96 ∧ IsGalois pencilField CoverField ∧
      Nat.card (CoverField ≃ₐ[pencilField] CoverField) = 96 := by
  apply parameter_quotient_of_chartDifference_zero
  have hr : rootEquation (algebraMap ℂ CoverField z) := by
    have hh := congrArg (algebraMap ℂ CoverField) z_rootEquation
    simpa [rootEquation, map_ofNat] using hh
  intro a g i
  exact Tower.difference_zero_of_packed_bounds a _ hr g i (h g i)

/-- The four packed arithmetic checks and their digit bounds yield exactly
96 biholomorphisms of the actual level-63 curve. -/
theorem card_coverAut_eq_96_of_packedRemainderBounds
    (h : ∀ g i : Fin 2, Tower.PackedRemainderBounds g i) : Nat.card CoverAut = 96 := by
  obtain ⟨h96,hG,_⟩ := parameter_quotient_of_packedRemainderBounds h
  let : IsGalois pencilField CoverField := hG
  let r := BranchObstruction.pencilBranchRoot z
  have hr : r^2+12*r+144 = 0 :=
    BranchObstruction.pencilBranchRoot_equation z (by simpa only [rootEquation] using z_rootEquation)
  obtain ⟨s₁,s₂,hs₁,hs₂⟩ := SexticChart.parameter_branch_squares r hr
  exact card_coverAut_eq_96_of_pencil_squares_centered_at_root h96 hr s₁ s₂ hs₁ hs₂

end
end Paper60.Level63
