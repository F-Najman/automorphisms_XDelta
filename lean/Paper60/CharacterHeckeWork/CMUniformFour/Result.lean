import Paper60.CharacterHeckeWork.EpsLocalId.Result
import Paper60.FullScanWork.Global69Bound

/-! # Stage CMUniformFour (parent C09): explicitly conditional assembly

The four levels `510, 570, 630, 840` all exceed `200` and lie outside `Levels.exactLevels`.
The uniform bound `EpsLocalId.cm_genus_bound_of_even` (with `Goal.Global69Bound` discharged by
`FullScanWork.Global69Bound.result`, and `EpsLocalId`, `ConductorLocal` proved) applied to the
trivial character gives the endpoint, **under the single named, unproved hypothesis
`DimensionBridge.RibetHeckeCount`**. -/

namespace Paper60.CharacterHeckeWork.CMUniformFour

open Paper60.CMBridgeWork

theorem not_mem_exactLevels_510 : (510 : ℕ) ∉ Paper60.Levels.exactLevels := by decide
theorem not_mem_exactLevels_570 : (570 : ℕ) ∉ Paper60.Levels.exactLevels := by decide
theorem not_mem_exactLevels_630 : (630 : ℕ) ∉ Paper60.Levels.exactLevels := by decide
theorem not_mem_exactLevels_840 : (840 : ℕ) ∉ Paper60.Levels.exactLevels := by decide

/-- The trivial character is even at every level. -/
theorem isEvenChar_one (N : ℕ) : DimensionBridge.IsEvenChar (1 : (ZMod N)ˣ →* ℂˣ) :=
  MonoidHom.one_apply _

/-- Uniform trivial-character specialization, in `ℕ`, from `RibetHeckeCount`. -/
theorem trivial_bound (HR : DimensionBridge.RibetHeckeCount) (N : ℕ) [NeZero N]
    (h200 : 200 < N) (hN : N ∉ Paper60.Levels.exactLevels) :
    2 * Module.finrank ℂ (DimensionBridge.cmSubspace N 1) + 1 <
      Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 N) := by
  have h := EpsLocalId.cm_genus_bound_of_even Paper60.FullScanWork.Global69Bound.result HR N
    h200 hN 1 (isEvenChar_one N)
  exact_mod_cast h

/-- **Conditional (named Ribet hypothesis).** The CMUniformFour endpoint. -/
theorem result : Paper60.CMBridgeWork.DimensionBridge.RibetHeckeCount →
    (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 510 1) + 1 <
        Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 510)) ∧
    (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 570 1) + 1 <
        Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 570)) ∧
    (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 630 1) + 1 <
        Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 630)) ∧
    (2 * Module.finrank ℂ (Paper60.CMBridgeWork.DimensionBridge.cmSubspace 840 1) + 1 <
        Paper60.Analytic.genus (CongruenceSubgroup.Gamma0 840)) := fun HR =>
  ⟨trivial_bound HR 510 (by norm_num) not_mem_exactLevels_510,
   trivial_bound HR 570 (by norm_num) not_mem_exactLevels_570,
   trivial_bound HR 630 (by norm_num) not_mem_exactLevels_630,
   trivial_bound HR 840 (by norm_num) not_mem_exactLevels_840⟩

end Paper60.CharacterHeckeWork.CMUniformFour
