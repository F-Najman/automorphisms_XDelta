import Paper60.OpusFour.Table2Mask
import Paper60.Row96Hecke.Assembly

/-! # `Γ₀(96)` in the residue-set interface of the Table 2 row modules

`Da = ⊤`, `S` the 32 units modulo 96, `mem_H_iff` and `neg_one_mem_Da`, so that
`certificates/opusbases/trans.py 96` can build the translation by `1/4` (queue item N9612). -/

namespace Paper60.OpusBases.G96

open CongruenceSubgroup
open scoped MatrixGroups

abbrev Da : Subgroup (ZMod 96)ˣ := ⊤

noncomputable abbrev H : Subgroup SL(2, ℤ) := gammaDelta 96 Da

/-- The units modulo 96. -/
def S : Finset (ZMod 96) := {1, 5, 7, 11, 13, 17, 19, 23, 25, 29, 31, 35, 37, 41, 43, 47, 49, 53, 55, 59, 61, 65, 67, 71, 73, 77, 79, 83, 85, 89, 91, 95}

theorem units_mem_S : ∀ u : (ZMod 96)ˣ, (u : ZMod 96) ∈ S := by decide +kernel

theorem mem_Da_iff {u : (ZMod 96)ˣ} : u ∈ Da ↔ (u : ZMod 96) ∈ S :=
  ⟨fun _ ↦ units_mem_S u, fun _ ↦ Subgroup.mem_top u⟩

theorem mem_H_iff (g : SL(2, ℤ)) :
    g ∈ H ↔ ((g 1 0 : ℤ) : ZMod 96) = 0 ∧ ((g 1 1 : ℤ) : ZMod 96) ∈ S := by
  rw [mem_gammaDelta_entries_iff]
  constructor
  · rintro ⟨h0, u, hu, he⟩
    exact ⟨h0, he ▸ mem_Da_iff.mp hu⟩
  · rintro ⟨h0, h1⟩
    have h4 : ∀ x ∈ S, x ^ 32 = 1 := by decide +kernel
    refine ⟨h0, Units.ofPowEqOne _ 32 (h4 _ h1) (by decide), ?_, ?_⟩
    · exact mem_Da_iff.mpr (by rw [Units.val_ofPowEqOne]; exact h1)
    · rw [Units.val_ofPowEqOne]

theorem neg_one_mem_Da : (-1 : (ZMod 96)ˣ) ∈ Da := Subgroup.mem_top _

theorem genus_H : Analytic.genus H = 9 := Row96Hecke.base_genus

end Paper60.OpusBases.G96
