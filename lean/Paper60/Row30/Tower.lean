import Paper60.Row30.Classification
import Paper60.SectionEight.ThirtyImages

/-! # Exact lift counts in the level-30 tower -/
namespace Paper60
open TauCeti Paper60.Analytic SectionEight SectionEight.Thirty SectionEight.ThirtyCovers
open NormalizerLean (pmOne)
open ClaudeWork.DescentModular Subgroup

/-- Table 1, zero-based row 8 in the same format as the other full orders. -/
theorem table1_row8_genus_full_aut :
    let r := NormalizerLean.Table1.entries (8 : Fin 42)
    letI : NeZero r.level := ⟨by decide⟩
    Analytic.genus (gammaDelta r.level r.subgroup) = 5 ∧
      Nat.card (Aut (gammaDelta r.level r.subgroup)) = 16 ∧
      ∀ u : Aut (gammaDelta r.level r.subgroup), IsModular u :=
  ⟨genus_middle, Row30.middle_classification⟩

namespace Row30
attribute [local instance] finite_aut finite_middle

theorem middle_two_lifts (v : Middle) :
    Nat.card {u : G // ∀ x, forget hD (u x) = v (forget hD x)} = 2 :=
  two_lifts (lifts_modular (middle_classification.2 v))

/-- The two descent images on the base coincide and have order eight. -/
theorem base_images :
    fullDescent.range = lowerDescent.range ∧ Nat.card fullDescent.range = 8 := by
  have he : N = ⊤ := top_unique fun u _ => M_le_N ((mem_modular u).mpr (x1_classification.2 u))
  have h := card_N
  rw [he, Subgroup.card_top] at h
  change Nat.card G = 4 * Nat.card fullDescent.range at h
  rw [show Nat.card G = 32 from x1_classification.1] at h
  have hf : Nat.card fullDescent.range = 8 := by omega
  have hbound := R.card_le_card_group
  rw [card_R] at hbound
  change 2 * Nat.card lowerDescent.range ≤ Nat.card Middle at hbound
  rw [show Nat.card Middle = 16 from card_middle] at hbound
  have : Finite lowerDescent.range := Finite.of_surjective _
    (MonoidHom.rangeRestrict_surjective lowerDescent)
  exact ⟨Subgroup.eq_of_le_of_card_ge full_le_lower (by omega), hf⟩

/-- A base automorphism has precisely four lifts to X₁(30) if modular
and none otherwise. This does not assume the order of Aut X₀(30). -/
theorem base_lifts (v : Lower) :
    Nat.card {u : G // ∀ x, forget (le_top : pmOne 30 ≤ ⊤) (u x) =
        v (forget (le_top : pmOne 30 ≤ ⊤) x)} =
      (by classical exact if IsModular v then 4 else 0 : ℕ) := by
  classical
  split
  · exact four_lifts ‹_›
  · rename_i h
    apply Nat.card_eq_zero.mpr
    left
    exact ⟨fun ⟨u,hu⟩ => h ((isModular_iff_of_descends (mem_zpowers _) _ u v hu).mp
      (x1_classification.2 u))⟩

end Row30
end Paper60
