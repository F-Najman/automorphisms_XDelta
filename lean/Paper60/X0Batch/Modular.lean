import Paper60.X0Aut.Level72

/-! Further modular counts in Section 8(a). The short test works at 36
of the 37 levels. Starter and X0Aut cover six of those levels. These are counts of the modular subgroup only. -/

namespace Paper60.X0Batch
open NormalizerLean NormalizerLean.IndexComputation
set_option maxHeartbeats 1500000

theorem modular22 :
    Nat.card {u : Analytic.Aut (gammaDelta 22 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 22 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular23 :
    Nat.card {u : Analytic.Aut (gammaDelta 23 ⊤) // Analytic.IsModular u} = 2 :=
  X0Aut.card_modular_top 23 (by norm_num) 1 2 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular26 :
    Nat.card {u : Analytic.Aut (gammaDelta 26 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 26 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular28 :
    Nat.card {u : Analytic.Aut (gammaDelta 28 ⊤) // Analytic.IsModular u} = 12 :=
  X0Aut.card_modular_top 28 (by norm_num) 2 12 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular29 :
    Nat.card {u : Analytic.Aut (gammaDelta 29 ⊤) // Analytic.IsModular u} = 2 :=
  X0Aut.card_modular_top 29 (by norm_num) 1 2 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular30 :
    Nat.card {u : Analytic.Aut (gammaDelta 30 ⊤) // Analytic.IsModular u} = 8 :=
  X0Aut.card_modular_top 30 (by norm_num) 1 8 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular31 :
    Nat.card {u : Analytic.Aut (gammaDelta 31 ⊤) // Analytic.IsModular u} = 2 :=
  X0Aut.card_modular_top 31 (by norm_num) 1 2 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular33 :
    Nat.card {u : Analytic.Aut (gammaDelta 33 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 33 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular34 :
    Nat.card {u : Analytic.Aut (gammaDelta 34 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 34 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular37 :
    Nat.card {u : Analytic.Aut (gammaDelta 37 ⊤) // Analytic.IsModular u} = 2 :=
  X0Aut.card_modular_top 37 (by norm_num) 1 2 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular38 :
    Nat.card {u : Analytic.Aut (gammaDelta 38 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 38 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular39 :
    Nat.card {u : Analytic.Aut (gammaDelta 39 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 39 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular40 :
    Nat.card {u : Analytic.Aut (gammaDelta 40 ⊤) // Analytic.IsModular u} = 16 :=
  X0Aut.card_modular_top 40 (by norm_num) 2 16 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular42 :
    Nat.card {u : Analytic.Aut (gammaDelta 42 ⊤) // Analytic.IsModular u} = 8 :=
  X0Aut.card_modular_top 42 (by norm_num) 1 8 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular43 :
    Nat.card {u : Analytic.Aut (gammaDelta 43 ⊤) // Analytic.IsModular u} = 2 :=
  X0Aut.card_modular_top 43 (by norm_num) 1 2 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular44 :
    Nat.card {u : Analytic.Aut (gammaDelta 44 ⊤) // Analytic.IsModular u} = 12 :=
  X0Aut.card_modular_top 44 (by norm_num) 2 12 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular45 :
    Nat.card {u : Analytic.Aut (gammaDelta 45 ⊤) // Analytic.IsModular u} = 24 :=
  X0Aut.card_modular_top 45 (by norm_num) 3 24 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular50 :
    Nat.card {u : Analytic.Aut (gammaDelta 50 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 50 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular54 :
    Nat.card {u : Analytic.Aut (gammaDelta 54 ⊤) // Analytic.IsModular u} = 36 :=
  X0Aut.card_modular_top 54 (by norm_num) 3 36 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular56 :
    Nat.card {u : Analytic.Aut (gammaDelta 56 ⊤) // Analytic.IsModular u} = 16 :=
  X0Aut.card_modular_top 56 (by norm_num) 2 16 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular57 :
    Nat.card {u : Analytic.Aut (gammaDelta 57 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 57 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular60 :
    Nat.card {u : Analytic.Aut (gammaDelta 60 ⊤) // Analytic.IsModular u} = 24 :=
  X0Aut.card_modular_top 60 (by norm_num) 2 24 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular61 :
    Nat.card {u : Analytic.Aut (gammaDelta 61 ⊤) // Analytic.IsModular u} = 2 :=
  X0Aut.card_modular_top 61 (by norm_num) 1 2 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular63 :
    Nat.card {u : Analytic.Aut (gammaDelta 63 ⊤) // Analytic.IsModular u} = 24 :=
  X0Aut.card_modular_top 63 (by norm_num) 3 24 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular80 :
    Nat.card {u : Analytic.Aut (gammaDelta 80 ⊤) // Analytic.IsModular u} = 48 :=
  X0Aut.card_modular_top 80 (by norm_num) 4 48 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular81 :
    Nat.card {u : Analytic.Aut (gammaDelta 81 ⊤) // Analytic.IsModular u} = 18 :=
  X0Aut.card_modular_top 81 (by norm_num) 3 18 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular84 :
    Nat.card {u : Analytic.Aut (gammaDelta 84 ⊤) // Analytic.IsModular u} = 24 :=
  X0Aut.card_modular_top 84 (by norm_num) 2 24 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular98 :
    Nat.card {u : Analytic.Aut (gammaDelta 98 ⊤) // Analytic.IsModular u} = 4 :=
  X0Aut.card_modular_top 98 (by norm_num) 1 4 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular100 :
    Nat.card {u : Analytic.Aut (gammaDelta 100 ⊤) // Analytic.IsModular u} = 12 :=
  X0Aut.card_modular_top 100 (by norm_num) 2 12 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

theorem modular108 :
    Nat.card {u : Analytic.Aut (gammaDelta 108 ⊤) // Analytic.IsModular u} = 108 :=
  X0Aut.card_modular_top 108 (by norm_num) 6 108 (by decide +kernel) (by decide +kernel)
    (by norm_num [psi, exactDivisors]; decide +kernel)

end Paper60.X0Batch
