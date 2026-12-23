import Paper60.OpusFour.Table2Status
import Paper60.OpusBases.T2Row2
import Paper60.OpusBases.T2Row7
import Paper60.OpusBases.T2Row11
import Paper60.OpusBases.T2Row12
import Paper60.OpusBases.T2Row22Hstab
import Paper60.OpusBases.T2Row24
import Paper60.OpusBases.T2Row26

/-! Exact Table 2 entries, indexed by the normalizer table.
The numerical orders, subgroups and levels are checked together. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000

namespace Paper60.OpusBases
open NormalizerLean.Table2 OpusFour

def table2ProvedRows : Finset (Fin 28) :=
  (FullLevel.TableTwo.provedRows ∪ table2Full) ∪ {2, 7, 11, 12, 22, 24, 26}

theorem card_table2ProvedRows : table2ProvedRows.card = 17 := by decide +kernel

theorem table2_analytic_orders (i : Fin 28) (hi : i ∈ table2ProvedRows) :
    let r := entries i
    letI : NeZero r.level := ⟨r.level_ne_zero⟩
    2 ≤ Analytic.genus (gammaDelta r.level r.subgroup) ∧
      Nat.card (Analytic.Aut (gammaDelta r.level r.subgroup)) = r.normalizerIndex ∧
      ∀ a : Analytic.Aut (gammaDelta r.level r.subgroup), Analytic.IsModular a := by
  rcases Finset.mem_union.mp hi with h | h
  · rcases Finset.mem_union.mp h with h | h
    · exact FullLevel.TableTwo.full_orders i h
    simp only [table2Full, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with rfl | rfl
    · exact ⟨(by decide : 2 ≤ 19).trans Table2Row5.genus_H.ge, table2_row5_full⟩
    · exact ⟨(by decide : 2 ≤ 46).trans Table2Row15.genus_H.ge, table2_row15_full⟩
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := T2Row2.table2_row2_full
    exact ⟨(by decide : 2 ≤ 9).trans h.1.ge, h.2⟩
  · have h := T2Row7.table2_row7_full
    exact ⟨(by decide : 2 ≤ 31).trans h.1.ge, h.2⟩
  · have h := T2Row11.table2_row11_full
    exact ⟨(by decide : 2 ≤ 33).trans h.1.ge, h.2⟩
  · have h := T2Row12.table2_row12_full
    exact ⟨(by decide : 2 ≤ 65).trans h.1.ge, h.2⟩
  · have h := T2Row22Hstab.table2_row22_full
    exact ⟨(by decide : 2 ≤ 109).trans h.1.ge, h.2⟩
  · have h := T2Row24.table2_row24_full
    exact ⟨(by decide : 2 ≤ 37).trans h.1.ge, h.2⟩
  · have h := T2Row26.table2_row26_full
    exact ⟨(by decide : 2 ≤ 73).trans h.1.ge, h.2⟩

end Paper60.OpusBases

#print axioms Paper60.OpusBases.card_table2ProvedRows
#print axioms Paper60.OpusBases.table2_analytic_orders
