import CheckScanPerDelta
import Paper60.Levels

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Exact
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanSpec

open scoped Classical
variable {N : ℕ} [NeZero N]

/-- The non-square-free list in Proposition 6.9. -/
def levels : List ℕ :=
  Levels.exactLevels.filter (fun n => n != 213 && n != 285 && n != 429)

/-- Failure of the strict inequality (6.10) for a proper signed subgroup. -/
def Fails (Δ : Subgroup (ZMod N)ˣ) : Prop :=
  (-1 : (ZMod N)ˣ) ∈ Δ ∧ 2 ≤ Δ.index ∧ ¬ perDelta Δ

/-- At j = 0 count all failures. For positive j count failures of index j. -/
noncomputable def count (n j : ℕ) : ℕ :=
  if h : n = 0 then 0 else
    letI : NeZero n := ⟨h⟩
    Nat.card {Δ : Subgroup (ZMod n)ˣ // Fails Δ ∧ (j = 0 ∨ Δ.index = j)}

noncomputable def goodLevels := levels.filter fun n => count n 0 == 0
noncomputable def badLevels := levels.filter fun n => count n 0 != 0

def AllPass (n : ℕ) : Prop :=
  ∀ [NeZero n] (Δ : Subgroup (ZMod n)ˣ), (-1 : (ZMod n)ˣ) ∈ Δ → 2 ≤ Δ.index → perDelta Δ

/-- Proposition 6.10. Counts refer to actual subgroups and the actual
character-space dimensions in `Scan.perDelta`. -/
def Proposition610 : Prop :=
  levels.Nodup ∧ levels.length = 55 ∧
  (levels.map fun n => count n 0).sum = 63 ∧
  badLevels.length = 26 ∧ goodLevels.length = 29 ∧ 6912 ∈ goodLevels ∧
  (∀ n ∈ goodLevels, AllPass n) ∧
  (∀ n ∈ levels, ∀ [NeZero n] (Δ : Subgroup (ZMod n)ˣ),
    Fails Δ → Δ.index = 2 ∨ Δ.index = 3 ∨ Δ.index = 4) ∧
  (levels.map fun n => count n 2).sum = 46 ∧
  (levels.map fun n => count n 3).sum = 2 ∧
  (levels.map fun n => count n 4).sum = 15

end Paper60.OggPort.Scan.Exact
