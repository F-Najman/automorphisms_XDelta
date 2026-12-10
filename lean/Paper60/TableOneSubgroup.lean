import Paper60.ExceptionalLevels

/-! Identification of the conductor-21 character kernel with the subgroup in the
level-63 row of Table 1 at normalizer-lean revision e285925. -/

namespace Paper60
namespace TableOne

def unit59 : (ZMod 63)ˣ := ZMod.unitOfCoprime 59 (by decide)
def unit37 : (ZMod 63)ˣ := ZMod.unitOfCoprime 37 (by decide)

private def residueTest (u : (ZMod 63)ˣ) : Prop :=
  (ZMod.unitsMap (by decide : 3 ∣ 63) u : ZMod 3) = 1 ↔
    (ZMod.unitsMap (by decide : 7 ∣ 63) u : ZMod 7) ^ 3 = 1

private theorem residueTest_iff (u : (ZMod 63)ˣ) : residueTest u ↔ u ∈ delta63 := by
  rw [mem_delta63_iff]
  rw [FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide) (Units.ne_zero _),
    FiniteField.isSquare_iff (by rw [ZMod.ringChar_zmod_n]; decide) (Units.ne_zero _),
    ZMod.card, ZMod.card]
  simp [residueTest]

/-- Every member of the character kernel occurs among the bounded products of
the generators recorded for the level-63 normalizer computation. -/
private theorem exhaust (u : (ZMod 63)ˣ) (hu : residueTest u) :
    ∃ (i : Fin 2) (j : Fin 6) (k : Fin 3),
      (-1 : (ZMod 63)ˣ) ^ i.val * unit59 ^ j.val * unit37 ^ k.val = u := by
  revert u
  unfold residueTest
  decide +kernel

theorem delta63_eq_table1 :
    delta63 = Subgroup.zpowers (-1 : (ZMod 63)ˣ) ⊔ Subgroup.zpowers unit59 ⊔
      Subgroup.zpowers unit37 ⊔ Subgroup.zpowers 1 := by
  simp only [Subgroup.zpowers_one_eq_bot, sup_bot_eq]
  let S := Subgroup.zpowers (-1 : (ZMod 63)ˣ) ⊔ Subgroup.zpowers unit59 ⊔ Subgroup.zpowers unit37
  apply le_antisymm
  · intro u hu
    obtain ⟨i, j, k, rfl⟩ := exhaust u ((residueTest_iff _).mpr hu)
    have h1 : (-1 : (ZMod 63)ˣ) ∈ S := (show Subgroup.zpowers (-1 : (ZMod 63)ˣ) ≤ S from le_trans le_sup_left le_sup_left) (Subgroup.mem_zpowers _)
    have h2 : unit59 ∈ S := (show Subgroup.zpowers unit59 ≤ S from le_trans le_sup_right le_sup_left) (Subgroup.mem_zpowers _)
    have h3 : unit37 ∈ S := (show Subgroup.zpowers unit37 ≤ S from le_sup_right) (Subgroup.mem_zpowers _)
    exact S.mul_mem (S.mul_mem (S.pow_mem h1 _) (S.pow_mem h2 _)) (S.pow_mem h3 _)
  · apply sup_le
    · apply sup_le
      · exact Subgroup.zpowers_le.mpr neg_one_mem_delta63
      · exact Subgroup.zpowers_le.mpr ((residueTest_iff _).mp (by unfold residueTest; decide))
    · exact Subgroup.zpowers_le.mpr ((residueTest_iff _).mp (by unfold residueTest; decide))

end TableOne
end Paper60
