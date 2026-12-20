import CheckX0Bases
import Check84
import Grid96Orders
import CheckOpusFourOrders
import CheckFiveArithmetic

/-! Full arithmetic orders for all 37 curves of the list in §8(a).
Keep the modular order and the full order separate at 37, 63 and 108. -/

set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Paper60.X0Batch

open ModularCurve AlgebraicCurve OggPort X0Aut
local notation "Qb" => AlgebraicClosure ℚ

/-- Zero-based indices in the 37 ordinary curves of §8(a). -/
def fullIndices : Finset (Fin 37) :=
  {0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36}

theorem card_fullIndices : fullIndices.card = 37 := by decide +kernel

theorem section8a_remaining :
    ((List.finRange 37).filter (· ∉ fullIndices)).map (fun i ↦ (section8a.get i).N) = [] := by
  decide +kernel

/-- The order on the Fourier field, with the factor two exactly at the
three exceptional ordinary levels. -/
theorem section8a_full_order (i : Fin 37) (hi : i ∈ fullIndices) :
    let r := section8a.get i
    letI : NeZero r.N := ⟨r.pos.ne'⟩
    let K := xHFunctionFieldBar r.N ⊤
    Nat.card (K ≃ₐ[Qb] K) =
      if r.N ∈ ({37, 63, 108} : Finset ℕ) then 2 * r.modular else r.modular := by
  let ι : Qb →ₐ[ℚ] ℂ := IsAlgClosed.lift
  simp only [fullIndices, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl
  · exact (X0_22_fourier_full_aut ι).2.1
  · exact (X0_23_fourier_full_aut ι).2.1
  · exact (X0_26_fourier_full_aut ι).2.1
  · exact (X0_28_fourier_full_aut ι).2.1
  · exact (X0_29_fourier_full_aut ι).2.1
  · exact (X0_30_fourier_full_aut ι).2.1
  · exact (X0_31_fourier_full_aut ι).2.1
  · exact (X0_33_fourier_full_aut ι).2.1
  · exact (X0_34_fourier_full_aut ι).2.1
  · exact (X0_35_fourier_full_aut ι).2.1
  · exact (five_counts ι).1.2.1
  · exact (X0_38_fourier_full_aut ι).2.1
  · exact (X0_39_fourier_full_aut ι).2.1
  · exact (X0_40_fourier_full_aut ι).2.1
  · exact (X0_42_fourier_full_aut ι).2.1
  · exact (X0_43_fourier_full_aut ι).2.1
  · exact (X0_44_fourier_full_aut ι).2.1
  · exact (X0_45_fourier_full_aut ι).2.1
  · exact (X0_48_fourier_full_aut ι).2.1
  · exact (X0_50_fourier_full_aut ι).2.1
  · exact (X0_54_fourier_full_aut ι).2.1
  · exact (X0_56_fourier_full_aut ι).2.1
  · exact (X0_57_fourier_full_aut ι).2.1
  · exact (X0_60_fourier_full_aut ι).2.1
  · exact (X0_61_fourier_full_aut ι).2.1
  · exact (five_counts ι).2.2.1.2.1
  · exact (X0_64_fourier_full_aut ι).2.1
  · exact (X0_72_fourier_full_aut ι).2.1
  · exact (X0_80_fourier_full_aut ι).2.1
  · exact (X0_81_fourier_full_aut ι).2.1
  · exact (X0_84_fourier_full_aut ι).2.1
  · exact (Paper60.X0_96_fourier_full_aut ι).2.1
  · exact (X0_98_fourier_full_aut ι).2.1
  · exact (X0_100_fourier_full_aut ι).2.1
  · exact (five_counts ι).2.2.2.2.2.1
  · exact (OpusFour.X0_128_fourier_full_aut ι).2.1
  · exact (X0_144_fourier_full_aut ι).2.1

end Paper60.X0Batch

#print axioms Paper60.X0Batch.card_fullIndices
#print axioms Paper60.X0Batch.section8a_remaining
#print axioms Paper60.X0Batch.section8a_full_order
