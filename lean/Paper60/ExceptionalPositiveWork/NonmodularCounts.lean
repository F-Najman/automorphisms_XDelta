import Paper60.Exceptional37Work.BaseOrder
import Paper60.Exceptional37Work.CoverOrder
import Paper60.Exceptional37Work.Intermediate
import Paper60.Exceptional108Work.FullOrder
import Paper60.Exceptional108Work.Count
import Paper60.Gamma0ThirtySevenExceptional

/-! # Counts of non-modular automorphisms for `X₀(37)`, `X_Δ₃₇(37)`, `X₀(108)`

Non-modular count = total count − modular count.

* `X₀(37)`: `4 − 2 = 2` (proved).
* `X₀(108)`: `216 − 108 = 108` (proved).
* `X_Δ₃₇(37)`: modular count `6` (proved) and total `∈ {12, 120}` (proved); the total `12`,
  hence the count `6`, is NOT proved: the missing input is `#Aut ≠ 120`.
  `nonmodular_delta37_mem` gives the unconditional statement `∈ {6, 114}`, and
  `nonmodular_counts_37_108_of_ne_120` the full conjunction under that single hypothesis. -/

namespace Paper60

open scoped MatrixGroups

/-- Non-modular count = total − modular count, for a finite automorphism group. -/
theorem nonmodular_card_add {H : Subgroup SL(2, ℤ)} [Finite (Analytic.Aut H)] :
    Nat.card {u : Analytic.Aut H // Analytic.IsModular u} +
      Nat.card {u : Analytic.Aut H // ¬ Analytic.IsModular u} = Nat.card (Analytic.Aut H) := by
  classical
  rw [← Nat.card_sum]
  exact (Nat.card_congr (Equiv.sumCompl (fun v : Analytic.Aut H ↦ Analytic.IsModular v)))

theorem nonmodular_count_gamma0_37 :
    Nat.card {u : Analytic.Aut (gammaDelta 37 ⊤) // ¬ Analytic.IsModular u} = 2 := by
  have hfin : Finite (Analytic.Aut (gammaDelta 37 ⊤)) :=
    Nat.finite_of_card_ne_zero (by rw [card_gamma0_37_aut]; decide)
  have h := nonmodular_card_add (H := gammaDelta 37 ⊤)
  rw [gamma0_37_modularAut_count, card_gamma0_37_aut] at h
  omega

theorem nonmodular_count_gamma0_108 :
    Nat.card {u : Analytic.Aut (gammaDelta 108 ⊤) // ¬ Analytic.IsModular u} = 108 := by
  have hfin : Finite (Analytic.Aut (gammaDelta 108 ⊤)) :=
    Nat.finite_of_card_ne_zero (by rw [card_gamma0_108_aut]; decide)
  have h := nonmodular_card_add (H := gammaDelta 108 ⊤)
  rw [gamma0_108_modularAut_count, card_gamma0_108_aut] at h
  omega

private theorem finite_delta37 : Finite (Analytic.Aut (gammaDelta 37 delta37)) :=
  Nat.finite_of_card_ne_zero (by
    have := Level37.twelve_le_card_delta37_aut
    omega)

/-- Unconditional: `X_Δ₃₇(37)` has 6 or 114 non-modular automorphisms. -/
theorem nonmodular_delta37_mem :
    Nat.card {u : Analytic.Aut (gammaDelta 37 delta37) // ¬ Analytic.IsModular u} ∈
      ({6, 114} : Finset ℕ) := by
  have hfin := finite_delta37
  have h := nonmodular_card_add (H := gammaDelta 37 delta37)
  have hm := card_coverAut_mem_two'
  rw [Level37.modular_count] at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm ⊢
  omega

/-- Conditional on `#Aut X_Δ₃₇(37) ≠ 120` (the one open input), the count is `6`. -/
theorem nonmodular_count_delta37_of_ne_120
    (h120 : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120) :
    Nat.card {u : Analytic.Aut (gammaDelta 37 delta37) // ¬ Analytic.IsModular u} = 6 := by
  have hfin := finite_delta37
  have h := nonmodular_card_add (H := gammaDelta 37 delta37)
  rw [Level37.modular_count, card_delta37_aut_of_ne_120 h120] at h
  omega

theorem nonmodular_counts_37_108_of_ne_120
    (h120 : Nat.card (Analytic.Aut (gammaDelta 37 delta37)) ≠ 120) :
    Nat.card {u : Analytic.Aut (gammaDelta 37 ⊤) // ¬ Analytic.IsModular u} = 2 ∧
    Nat.card {u : Analytic.Aut (gammaDelta 37 delta37) // ¬ Analytic.IsModular u} = 6 ∧
    Nat.card {u : Analytic.Aut (gammaDelta 108 ⊤) // ¬ Analytic.IsModular u} = 108 :=
  ⟨nonmodular_count_gamma0_37, nonmodular_count_delta37_of_ne_120 h120,
    nonmodular_count_gamma0_108⟩

#print axioms nonmodular_count_gamma0_37
#print axioms nonmodular_count_gamma0_108
#print axioms nonmodular_delta37_mem
#print axioms nonmodular_counts_37_108_of_ne_120

end Paper60
