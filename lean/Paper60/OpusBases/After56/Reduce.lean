import Paper60.X0Batch.Basic
import Paper60.X0Batch.Genera
import Paper60.X0Batch.Modular

/-! # Reductions of `X0Batch.Full` to an upper bound below twice the modular count

For the levels 34, 39, 43, 45, 57 and 60 of Section 8(a) the genus and the modular count are
already checked (`X0Batch.genusN`, `X0Batch.modularN`). Since the modular subgroup has order
dividing the full order, any bound strictly below twice the modular count gives `Full`
(`X0Batch.full_of_le`). The same holds for the meromorphic function field, whose automorphism
group has the same order (`X0Batch.card_aut_eq_card_fieldAut`). -/

namespace Paper60.OpusBases.After56

open Paper60.X0Batch

/-- A bound on the function-field automorphism group of `X₀(N)` bounds the analytic group. -/
theorem full_of_field_le {N : ℕ} [NeZero N] {g m B : ℕ}
    (hg : Analytic.genus (gammaDelta N ⊤) = g) (h2 : 2 ≤ g)
    (hmod : Nat.card {u : Analytic.Aut (gammaDelta N ⊤) // Analytic.IsModular u} = m)
    (hle : Nat.card (K0 N ≃ₐ[ℂ] K0 N) ≤ B) (hB : B < 2 * m) : Full N g m :=
  full_of_le hg h2 hmod ((card_aut_eq_card_fieldAut (N := N)).trans_le hle) hB

/-- **Level 60.** Fewer than 48 automorphisms suffice. -/
theorem full60_of_lt (h : Nat.card (Analytic.Aut (gammaDelta 60 ⊤)) < 48) : Full 60 7 24 :=
  full_of_le genus60 (by decide) modular60 (Nat.le_pred_of_lt h) (by decide)

theorem full60_of_field_lt (h : Nat.card (K0 60 ≃ₐ[ℂ] K0 60) < 48) : Full 60 7 24 :=
  full_of_field_le genus60 (by decide) modular60 (Nat.le_pred_of_lt h) (by decide)

/-- **Level 57.** Fewer than 8 automorphisms suffice. -/
theorem full57_of_field_lt (h : Nat.card (K0 57 ≃ₐ[ℂ] K0 57) < 8) : Full 57 5 4 :=
  full_of_field_le genus57 (by decide) modular57 (Nat.le_pred_of_lt h) (by decide)

theorem full34_of_field_lt (h : Nat.card (K0 34 ≃ₐ[ℂ] K0 34) < 8) : Full 34 3 4 :=
  full_of_field_le genus34 (by decide) modular34 (Nat.le_pred_of_lt h) (by decide)

theorem full39_of_field_lt (h : Nat.card (K0 39 ≃ₐ[ℂ] K0 39) < 8) : Full 39 3 4 :=
  full_of_field_le genus39 (by decide) modular39 (Nat.le_pred_of_lt h) (by decide)

theorem full43_of_field_lt (h : Nat.card (K0 43 ≃ₐ[ℂ] K0 43) < 4) : Full 43 3 2 :=
  full_of_field_le genus43 (by decide) modular43 (Nat.le_pred_of_lt h) (by decide)

theorem full45_of_field_lt (h : Nat.card (K0 45 ≃ₐ[ℂ] K0 45) < 48) : Full 45 3 24 :=
  full_of_field_le genus45 (by decide) modular45 (Nat.le_pred_of_lt h) (by decide)

end Paper60.OpusBases.After56

#print axioms Paper60.OpusBases.After56.full60_of_lt
#print axioms Paper60.OpusBases.After56.full60_of_field_lt
#print axioms Paper60.OpusBases.After56.full57_of_field_lt
#print axioms Paper60.OpusBases.After56.full45_of_field_lt
