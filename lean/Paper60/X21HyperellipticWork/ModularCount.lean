import Paper60.NextCountsWork.Level21

/-! The subgroup `Δ = ⟨-1, 8⟩ ≤ (ℤ/21ℤ)ˣ` of §8.1, its index, the genus of `X_Δ(21)` and the
number of modular automorphisms of the compact analytic curve.

The genus and the modular count are transported from Table 1, row 0, where the same subgroup is
listed as `⟨-1, 13, 8⟩` (`NextCountsWork/L21Genus.lean`, `AutomorphismTables.lean`). -/

namespace Paper60.X21HyperellipticWork

open CongruenceSubgroup Paper60.Analytic

/-- The residue `8` as a unit modulo `21`. -/
def unit8 : (ZMod 21)ˣ := ZMod.unitOfCoprime 8 (by decide)

/-- The subgroup `Δ = ⟨-1, 8⟩ = {±1, ±8}` of `(ℤ/21ℤ)ˣ` in §8.1. -/
def delta21 : Subgroup (ZMod 21)ˣ := Subgroup.zpowers (-1) ⊔ Subgroup.zpowers unit8

theorem neg_one_mem_delta21 : (-1 : (ZMod 21)ˣ) ∈ delta21 :=
  (le_sup_left : Subgroup.zpowers (-1) ≤ delta21) (Subgroup.mem_zpowers _)

theorem unit8_mem_delta21 : unit8 ∈ delta21 :=
  (le_sup_right : Subgroup.zpowers unit8 ≤ delta21) (Subgroup.mem_zpowers _)

/-- `Δ` is the subgroup of Table 1, row 0 (generated there by `-1`, `13` and `8`). -/
theorem delta21_eq_table : delta21 = L21.D21 := by
  apply le_antisymm
  · apply sup_le
    · exact Subgroup.zpowers_le.mpr L21.neg_one_mem_D21
    · refine Subgroup.zpowers_le.mpr ?_
      exact (show Subgroup.zpowers (NormalizerLean.Table1.entries 0).unit₂ ≤ L21.D21 from
        le_trans le_sup_right le_sup_left) (Subgroup.mem_zpowers _)
  · change Subgroup.zpowers (-1) ⊔ Subgroup.zpowers (NormalizerLean.Table1.entries 0).unit₁ ⊔
        Subgroup.zpowers (NormalizerLean.Table1.entries 0).unit₂ ⊔
        Subgroup.zpowers (NormalizerLean.Table1.entries 0).unit₃ ≤ delta21
    refine sup_le (sup_le (sup_le ?_ ?_) ?_) ?_
    · exact Subgroup.zpowers_le.mpr neg_one_mem_delta21
    · refine Subgroup.zpowers_le.mpr ?_
      have h : ∀ v : (ZMod 21)ˣ, (v : ZMod 21) = 13 → v ∈ delta21 := fun v hv ↦ by
        have : v = -1 * unit8 := Units.ext (by rw [hv]; decide)
        rw [this]
        exact delta21.mul_mem neg_one_mem_delta21 unit8_mem_delta21
      exact h _ (by decide)
    · refine Subgroup.zpowers_le.mpr ?_
      have h : ∀ v : (ZMod 21)ˣ, (v : ZMod 21) = 8 → v ∈ delta21 := fun v hv ↦ by
        have : v = unit8 := Units.ext (by rw [hv]; decide)
        rw [this]
        exact unit8_mem_delta21
      exact h _ (by decide)
    · refine Subgroup.zpowers_le.mpr ?_
      have h : ∀ v : (ZMod 21)ˣ, (v : ZMod 21) = 1 → v ∈ delta21 := fun v hv ↦ by
        have : v = 1 := Units.ext (by rw [hv]; rfl)
        rw [this]
        exact delta21.one_mem
      exact h _ (by decide)

/-- `Δ` has index three in `(ℤ/21ℤ)ˣ`. -/
theorem index_delta21 : delta21.index = 3 := by
  rw [delta21_eq_table]
  exact L21.D21_index

/-- The compact analytic curve `X_Δ(21)` has genus three. -/
theorem genus_delta21 : Analytic.genus (gammaDelta 21 delta21) = 3 := by
  rw [delta21_eq_table]
  exact L21.genus_H

/-- The compact analytic curve `X_Δ(21)` has exactly twelve modular automorphisms. -/
theorem card_modularAut_delta21 :
    Nat.card {u : Aut (gammaDelta 21 delta21) // IsModular u} = 12 := by
  rw [delta21_eq_table]
  have h := table1_modularAutomorphisms (0 : Fin 42)
  change Nat.card {u : Aut (gammaDelta 21 L21.D21) // IsModular u} =
    (NormalizerLean.Table1.entries 0).modularCount at h
  have h12 : (NormalizerLean.Table1.entries 0).modularCount = 12 := by decide
  exact h.trans h12

end Paper60.X21HyperellipticWork
