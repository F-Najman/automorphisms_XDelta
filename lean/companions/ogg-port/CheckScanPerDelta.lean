import CheckScanTrace
import CheckScanSmall
import CheckScanTrivialNew

/-! # The subgroup test following Proposition 6.9

Sum the dimensions of the actual character spaces, including oldforms.
The score inequality of the manuscript is then sufficient for the CM
inequality at the specified subgroup. One can also supply sharper bounds
for individual characters.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven FullScanSpec
open IndependentWork.HeckeInclusion TauCeti HeckeRing.GL2
open scoped Classical

noncomputable section

variable {N : ℕ} [NeZero N] (Δ : Subgroup (ZMod N)ˣ)

theorem finrank_actual_eq (χ : (ZMod N)ˣ →* ℂˣ) :
    Module.finrank ℂ (actualSpace N χ) = Nat.card (charIndices N χ) := by
  obtain ⟨s, hc, hm, hn, _⟩ := trace_normOp_restrict N (actualSpace N χ)
  have he : ∀ i, i ∈ s ↔ i ∈ charIndices N χ := by
    intro i
    constructor
    · intro hi
      obtain ⟨x, hx, hxi⟩ := hn i hi
      exact mem_charIndices_of_repr_ne_zero N χ i hx hxi
    · exact fun hi => hm i (lrForm_mem_actualSpace i hi)
  have eq : (s : Set (LRIndex N 2)) = charIndices N χ := Set.ext he
  rw [← hc, ← eq]
  change s.card = Nat.card ↥s
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]

theorem genus_sum :
    Analytic.genus (gammaDelta N Δ) =
      ∑ χ : deltaCharacters Δ, Module.finrank ℂ (actualSpace N χ.val) := by
  rw [← Trivial.compatible_count, ← Nat.card_congr (splitAll Δ), Nat.card_sigma]
  exact Finset.sum_congr rfl fun χ _ => (finrank_actual_eq χ.val).symm

/-- A signed sum avoids truncation at zero for characters contributing
less than half their dimension. -/
def excess (B : deltaCharacters Δ → ℤ) : ℤ :=
  ∑ χ : deltaCharacters Δ, (2 * B χ - (Module.finrank ℂ (actualSpace N χ.val) : ℤ))

theorem excess_eq (B : deltaCharacters Δ → ℤ) :
    excess Δ B = 2 * ∑ χ, B χ - Analytic.genus (gammaDelta N Δ) := by
  rw [excess, Finset.sum_sub_distrib, ← Finset.mul_sum, genus_sum, Nat.cast_sum]

theorem cm_of_excess (B : deltaCharacters Δ → ℤ)
    (hu : ∀ χ, (Module.finrank ℂ (cmSubspace N χ.val) : ℤ) ≤ B χ)
    (h : excess Δ B < -1) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  have hb : (Module.finrank ℂ (cmSubspaceDelta N Δ) : ℤ) ≤ ∑ χ, B χ := by
    rw [dimension_sum, Nat.cast_sum]
    exact Finset.sum_le_sum fun χ _ => hu χ
  rw [excess_eq] at h
  omega

def perDelta : Prop :=
  excess Δ (fun χ => paperScore N (EvenCharacterTypes.code N χ.val)) < -1

theorem cm_of_perDelta (hs : (-1 : (ZMod N)ˣ) ∈ Δ) (h : perDelta Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  refine cm_of_excess Δ _ ?_ h
  intro χ
  have he := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  exact CharacterHeckeWork.EpsLocalId.finrank_cm_le_paperScore Ribet.count N χ.val (he _ hs)

#print axioms finrank_actual_eq
#print axioms genus_sum
#print axioms excess_eq
#print axioms cm_of_excess
#print axioms cm_of_perDelta

end
end Paper60.OggPort.Scan
