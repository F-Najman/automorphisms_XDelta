import Definitions.Def_CohCarrier_Level
import Paper60.Congruence

open CongruenceSubgroup

namespace Paper60.OggPort

/-- The arithmetic FLT model uses the same subgroup as Paper 60's analytic model. -/
theorem gammaH_eq_gammaDelta (N : ℕ) (H : Subgroup (ZMod N)ˣ) :
    CohCarrier.GammaH N H = Paper60.gammaDelta N H := by
  have he : CohCarrier.gamma0Units N = Paper60.gamma0UnitMap N := by
    ext1 γ
    exact Units.ext rfl
  unfold CohCarrier.GammaH Paper60.gammaDelta
  rw [he]

/-- At the level of matrices, FLT's diamond label is the inverse of Paper 60's unit. -/
theorem upperLeft_eq_inv_lowerRight (N : ℕ) (γ : Gamma0 N) :
    ((γ.val 0 0 : ℤ) : ZMod N) = ((Paper60.gamma0UnitMap N γ)⁻¹ : (ZMod N)ˣ).val := by
  have he : CohCarrier.gamma0Units N γ = Paper60.gamma0UnitMap N γ := Units.ext rfl
  rw [← he]
  rfl

theorem translation_mem_gammaH (N : ℕ) (H : Subgroup (ZMod N)ˣ) :
    ModularGroup.T ∈ CohCarrier.GammaH N H := by
  rw [gammaH_eq_gammaDelta]
  apply Paper60.gamma1_le_gammaDelta
  simp [Gamma1_mem]

#print axioms gammaH_eq_gammaDelta
#print axioms upperLeft_eq_inv_lowerRight
#print axioms translation_mem_gammaH

end Paper60.OggPort
