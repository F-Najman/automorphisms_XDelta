import NormalizerLean.Index
import Paper60.Levels
import Paper60.NormalizerOrder
import TauCeti.LinearAlgebra.Matrix.SpecialLinearGroup.Projective

/-! The integral and projective indices of the intermediate congruence subgroup. -/

namespace Paper60.GonalityBridge

open scoped MatrixGroups

/-- At positive level, the index of `Γ₀(N)` in `SL₂(ℤ)` is Dedekind's psi function. -/
theorem gamma0_index_eq (N : ℕ) [NeZero N] :
    (CongruenceSubgroup.Gamma0 N).index = Levels.psi N := by
  have h : ((CongruenceSubgroup.Gamma0 N).index : ℚ) = (Levels.psi N : ℚ) := by
    rw [NormalizerLean.Gamma0_index', Levels.psi_eq_rational_product (NeZero.ne N)]
    rfl
  exact_mod_cast h

/-- The factor over `Γ₀(N)` is the index of the subgroup of units. -/
theorem gammaDelta_index_eq (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ) :
    (gammaDelta N Δ).index = Δ.index * Levels.psi N := by
  rw [← Subgroup.relIndex_mul_index (gammaDelta_le_gamma0 N Δ),
    gammaDelta_eq_normalizerLean, NormalizerLean.relindex_GammaDelta', gamma0_index_eq]

/-- For signed `Δ`, adjoining the center has no effect on the index. -/
theorem gammaDelta_withCenter_index_eq (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    (gammaDelta N Δ).withCenter.index = Δ.index * Levels.psi N := by
  rw [Subgroup.withCenter_eq_self_iff.mpr
    (Matrix.SpecialLinearGroup.center_le_iff_neg_one_mem.mpr
      ((neg_one_mem_gammaDelta_iff N Δ).mpr hΔ)), gammaDelta_index_eq]

/-- At positive level, the image of the signed subgroup in `PSL₂(ℤ)` has index
`[ (ℤ/Nℤ)ˣ : Δ ] · ψ(N)`. -/
theorem gammaDelta_projective_index_eq (N : ℕ) [NeZero N] (Δ : Subgroup (ZMod N)ˣ)
    (hΔ : (-1 : (ZMod N)ˣ) ∈ Δ) :
    ((gammaDelta N Δ).map (QuotientGroup.mk' (Subgroup.center SL(2, ℤ)))).index =
      Δ.index * Levels.psi N := by
  rw [Matrix.SpecialLinearGroup.index_map_mk'_of_neg_one_mem
    ((neg_one_mem_gammaDelta_iff N Δ).mpr hΔ), gammaDelta_index_eq]

end Paper60.GonalityBridge
