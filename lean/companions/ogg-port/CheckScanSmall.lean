import CheckRibetComplete
import Paper60.FullScanWork.Small69
import Paper60.FullScanWork.Global69Bound
import Paper60.CharacterHeckeWork.EpsLocalId.Result
import Paper60.SectionSeven.CM

/-! # The uniform CM test at levels 13 through 200

Use the verified small-level computation of Proposition 6.9. Its complement
gives the strict genus inequality simultaneously for every even character.
Ribet's classification and the local conductor calculation transfer the
score to the actual CM cusp subspace.
-/

set_option autoImplicit false
namespace Paper60.OggPort.Scan
open CMBridgeWork CMBridgeWork.DimensionBridge SectionSeven CongruenceSubgroup
open FullScanSpec FullScanWork

/-- All levels in the range of Section 8 passing the uniform score test. -/
def smallLevels : List ℕ :=
  (List.range' 13 188).filter fun n => n ∉ Small69.smallFails

theorem mem_smallLevels {N : ℕ} :
    N ∈ smallLevels ↔ 13 ≤ N ∧ N ≤ 200 ∧ N ∉ Small69.smallFails := by
  rw [smallLevels, List.mem_filter, List.mem_range'_1, decide_eq_true_eq, and_assoc]
  apply and_congr_right'
  apply and_congr_left'
  omega

theorem smallLevels_length : smallLevels.length = 123 := by decide +kernel

theorem smallLevels_nodup : smallLevels.Nodup := (List.nodup_range' _ (by decide)).filter _

variable (N : ℕ) [NeZero N] (hn : N ∈ smallLevels)

include hn in
/-- Uniform inequality for each even nebentypus, including the trivial one. -/
theorem cm_small_character (χ : (ZMod N)ˣ →* ℂˣ) (he : IsEvenChar χ) :
    2 * Module.finrank ℂ (cmSubspace N χ) + 1 < Analytic.genus (Gamma0 N) := by
  obtain ⟨hl, hu, hfail⟩ := mem_smallLevels.mp hn
  have h2 : 2 ≤ N := by omega
  have hc := EvenCharacterTypes.evenSelection_code N χ he
  have hs : 2 * paperScore N (EvenCharacterTypes.code N χ) + 1 <
      (Analytic.genus (Gamma0 N) : ℤ) := by
    by_cases h : N ∈ candidates
    · have hnf : ¬ flagged N := fun hf => hfail ((Small69.small_iff N h2 hu).mp ⟨h, hf⟩)
      exact Global69Bound.of_not_flagged h2 hnf _ hc
    · exact Global69Bound.of_noncandidate h2 h _ hc
  have hb := CharacterHeckeWork.EpsLocalId.finrank_cm_le_paperScore Ribet.count N χ he
  omega

include hn in
/-- The numerical CM hypothesis of Proposition 4.1(a,c) holds for every
signed subgroup at these 123 levels. -/
theorem cm_small (Δ : Subgroup (ZMod N)ˣ) (hs : (-1 : (ZMod N)ˣ) ∈ Δ) :
    2 * Module.finrank ℂ (cmSubspaceDelta N Δ) + 1 < Analytic.genus (gammaDelta N Δ) := by
  apply cm_inequality_gammaDelta_of_character_bounds N Δ hs
  intro χ
  have hχ := (CommGroup.mem_subgroupOrderIsoSubgroupMonoidHom_iff ℂ Δ χ.val).mp χ.property
  exact cm_small_character N hn χ.val (hχ _ hs)

#print axioms smallLevels_length
#print axioms smallLevels_nodup
#print axioms cm_small_character
#print axioms cm_small

end Paper60.OggPort.Scan
