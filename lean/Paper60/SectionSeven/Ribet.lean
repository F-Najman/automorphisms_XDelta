import Paper60.CMBridgeWork.RibetModulus
import Paper60.SectionSeven.CM

/-! # The CM estimate in §7 uses only a good-prime converse of Proposition 6.1

The upper bound does not require that every theta series is modular. -/

namespace Paper60.SectionSeven

open CongruenceSubgroup CMBridgeWork CMBridgeWork.DimensionBridge
open CMBridgeWork.IdealCharacters TauCeti
open scoped MatrixGroups

theorem cm_inequality_of_ribetDivisibility (hr : RibetDivisibility) (N : ℕ) [NeZero N]
    (hN : 200 < N) (hex : N ∉ Levels.exactLevels) (χ : (ZMod N)ˣ →* ℂˣ)
    (hχ : IsEvenChar χ) :
    2 * Module.finrank ℂ (cmSubspace N χ) + 1 < Analytic.genus (Gamma0 N) := by
  have hle := cm_upper hr hχ
  rw [BridgeAssembly.B_eq_EC] at hle
  have hb := (EvenCharacterTypes.result.2.2.2.2.2.2 FullScanWork.Global69Bound.result
    N hN hex χ hχ).2.2 CharacterHeckeWork.EpsLocalId.result
      CharacterHeckeWork.ConductorLocal.result _ hle
  exact_mod_cast hb

/-- At every level outside the 58 exceptions, the upper-bound direction is
enough for the CM inequality on all signed intermediate cusp spaces. -/
theorem cm_inequality_gammaDelta_of_ribetDivisibility (hr : RibetDivisibility)
    (N : ℕ) [NeZero N] (hN : 200 < N) (hex : N ∉ Levels.exactLevels)
    (Δ : Subgroup (ZMod N)ˣ) (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  apply cm_inequality_gammaDelta_of_character_bounds N Δ hneg
  intro χ
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  exact cm_inequality_of_ribetDivisibility hr N hN hex χ.val (hχ _ hneg)

/-- No primitivity or minimal conductor theorem is needed for this implication. -/
theorem cm_inequality_gammaDelta_of_ribetModulus (hr : RibetModulus)
    (N : ℕ) [NeZero N] (hN : 200 < N) (hex : N ∉ Levels.exactLevels)
    (Δ : Subgroup (ZMod N)ˣ) (hneg : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) :=
  cm_inequality_gammaDelta_of_ribetDivisibility hr.divisibility N hN hex Δ hneg

end Paper60.SectionSeven
