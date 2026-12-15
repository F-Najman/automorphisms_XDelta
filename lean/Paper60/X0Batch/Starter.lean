import Paper60.X0Aut.Level72
import Paper60.Gamma0ThirtySeven
import Paper60.NormalizerOrder
import Paper60.FullLevel.FixedPoint
import Paper60.NearHurwitzWork.GapChecks2

/-! Initial checks for the ordinary X₀ curves in Section 8(a).
This module counts the modular subgroup. Each full order needs its own upper bound. -/

namespace Paper60.X0Batch
open NormalizerLean NormalizerLean.IndexComputation
open Matrix.SpecialLinearGroup MulAction TauCeti CongruenceSubgroup
open scoped MatrixGroups OnePoint UpperHalfPlane

/-- The intended conclusion includes genus, full order, and modularity. -/
def Full (N : ℕ) [NeZero N] (g m : ℕ) : Prop :=
  Analytic.genus (gammaDelta N ⊤) = g ∧
  Nat.card (Analytic.Aut (gammaDelta N ⊤)) = m ∧
  ∀ a : Analytic.Aut (gammaDelta N ⊤), Analytic.IsModular a

theorem modular64 :
    Nat.card {u : Analytic.Aut (gammaDelta 64 ⊤) // Analytic.IsModular u} = 96 :=
  X0Aut.card_modular_top 64 (by norm_num) 8 96 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular144 :
    Nat.card {u : Analytic.Aut (gammaDelta 144 ⊤) // Analytic.IsModular u} = 288 :=
  X0Aut.card_modular_top 144 (by norm_num) 12 288 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular128 :
    Nat.card {u : Analytic.Aut (gammaDelta 128 ⊤) // Analytic.IsModular u} = 128 :=
  X0Aut.card_modular_top 128 (by norm_num) 8 128 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

/-- Translate numerical checks into a genus for the actual compact curve. -/
theorem genus_of_checks (N : ℕ) [NeZero N] (g μ e₂ e₃ c : ℕ)
    (hi : (Gamma0 N).index = μ)
    (h₂ : Nat.card {x : ZMod N // x ^ 2 + 1 = 0} = e₂)
    (h₃ : Nat.card {x : ZMod N // x ^ 2 - x + 1 = 0} = e₃)
    (hc : (∑ d ∈ N.divisors, (d.gcd (N / d)).totient) = c)
    (hnum : 12 * g + 3 * e₂ + 4 * e₃ + 6 * c = 12 + μ) :
    Analytic.genus (gammaDelta N ⊤) = g := by
  have aux : ∀ (H : Subgroup SL(2, ℤ)) [H.FiniteIndex], H = Gamma0 N →
      Analytic.genus H = g := by
    intro H _ he
    subst he
    have hcent : (Gamma0 N).withCenter = Gamma0 N :=
      Subgroup.withCenter_eq_self_iff.mpr (center_le_iff_neg_one_mem.mpr
        (CongruenceSubgroup.neg_one_mem_Gamma0 (N := N)))
    have eq := (Gamma0 N).twelve_mul_genus_compactifiedQuotient_map_sl2zToPSL2R_add
    rw [card_orderTwoElliptic_Gamma0, card_orderThreeElliptic_Gamma0, hcent, hi,
      h₂, h₃] at eq
    change 12 * Analytic.genus (Gamma0 N) + 3 * e₂ + 4 * e₃ +
      6 * Nat.card ((Gamma0 N).map sl2zToPSL2R).CuspOrbit = 12 + μ at eq
    rw [card_cuspOrbit_Gamma0, hc] at eq
    omega
  exact aux _ (gammaDelta_top N)

/-- Use the same five inputs from the worksheet at the other levels. -/
theorem genus64 : Analytic.genus (gammaDelta 64 ⊤) = 3 := by
  apply genus_of_checks 64 3 96 0 0 12
  · have h := Gamma0_index_mul_prod_primeFactors (N := 64)
    rw [show (64 : ℕ).primeFactors = {2} by decide +kernel] at h
    simp at h
    omega
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · rw [Nat.card_eq_fintype_card]
    decide +kernel
  · decide +kernel
  · decide

end Paper60.X0Batch
