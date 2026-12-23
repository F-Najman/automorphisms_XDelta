import Paper60.OpusFour.Tgap
import Paper60.X0Aut.Level72
import Paper60.X0Batch.Cover69
import Paper60.OpusFour.Unramified120

/-! # Candidate orders for `X₀(69)` and `X₀(120)`

The bases of Table 1 rows 32 and 38. `modular69`, `modular120`: the normalizer formula
(`X0Aut.card_modular_top`) gives 4 and 32 modular automorphisms. With the genera 7 and 17
(`X0Batch.Cover69.base_genus`, `Unramified120.base_genus`), `Tgap.card_aut_mem_candidates` leaves
30 of the 126 multiples of 4 up to `84 · 6`, and 15 of the 42 multiples of 32 up to `84 · 16`.
The Hurwitz value `84 (g − 1)` is still among the candidates, so these are lists of possible
orders, not new upper bounds. -/

namespace Paper60.OpusFour.TgapBases

open NormalizerLean NormalizerLean.IndexComputation Paper60.OpusFour.Tgap

theorem modular69 : Nat.card {u : Analytic.Aut (gammaDelta 69 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 69 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular120 :
    Nat.card {u : Analytic.Aut (gammaDelta 120 ⊤) // Analytic.IsModular u} = 32 :=
  X0Aut.card_modular_top 120 (by norm_num) 2 32 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

set_option maxHeartbeats 1000000 in
/-- `X₀(69)`: genus 7, 4 modular automorphisms; 30 candidates instead of 126. -/
theorem X0_69 : Nat.card (Analytic.Aut (gammaDelta 69 ⊤)) ∈
    ([4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72, 80, 84, 96, 108, 112,
      120, 144, 180, 216, 240, 288, 504] : List ℕ) := by
  have h := card_aut_mem_candidates (gammaDelta 69 ⊤) X0Batch.Cover69.base_genus (by norm_num)
    modular69
  rwa [show candidates 7 4 = [4, 8, 12, 16, 20, 24, 28, 32, 36, 40, 44, 48, 52, 56, 60, 64, 68, 72,
    80, 84, 96, 108, 112, 120, 144, 180, 216, 240, 288, 504] by decide +kernel] at h

theorem X0_69_strict : (candidates 7 4).length < (naive 7 4).length := by decide +kernel

set_option maxHeartbeats 1000000 in
/-- `X₀(120)`: genus 17, 32 modular automorphisms; 15 candidates instead of 42. -/
theorem X0_120 : Nat.card (Analytic.Aut (gammaDelta 120 ⊤)) ∈
    ([32, 64, 96, 128, 160, 192, 256, 288, 320, 384, 480, 576, 640, 768, 1344] : List ℕ) := by
  have h := card_aut_mem_candidates (gammaDelta 120 ⊤) OpusFour.Unramified120.base_genus
    (by norm_num) modular120
  rwa [show candidates 17 32 =
    [32, 64, 96, 128, 160, 192, 256, 288, 320, 384, 480, 576, 640, 768, 1344] by decide +kernel] at h

theorem X0_120_strict : (candidates 17 32).length < (naive 17 32).length := by decide +kernel

end Paper60.OpusFour.TgapBases

#print axioms Paper60.OpusFour.TgapBases.modular69
#print axioms Paper60.OpusFour.TgapBases.modular120
#print axioms Paper60.OpusFour.TgapBases.X0_69
#print axioms Paper60.OpusFour.TgapBases.X0_120
#print axioms Paper60.OpusFour.TgapBases.X0_120_strict
