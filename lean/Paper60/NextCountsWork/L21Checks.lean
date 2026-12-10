import Paper60.NextCountsWork.L21Eis
import Paper60.NextCountsWork.L21Data

/-! # Kernel checks of the level-`21` `q`-expansion tables

Each step of the computation of the first `113` coefficients (the Sturm bound for weight `14`
on `Γ_Δ(21)` is `14 · 96 / 12 = 112`) is checked by `decide +kernel` against the generated
literal tables of `L21Data.lean`. -/

namespace Paper60.L21

open Data

/-- Table lookup. -/
def gd (l : List (ℤ × ℤ)) (n : ℕ) : ℤ × ℤ := l.getD n 0

/-- Cauchy product in `ℤ[ω]`. -/
def wconv (a b : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, wmul (a p.1) (b p.2)

/-- The `n`-th coefficient of `D f` from that of `f`. -/
def wder (a : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ := ((n : ℤ) * (a n).1, (n : ℤ) * (a n).2)

def combA (e11 e13 e31 e51 e53 : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  wmul (5, 4) (wconv e11 e11 n) + wmul (30, 45) (wconv e11 e13 n) +
    wmul (-9, -45) (wconv e13 e13 n) + wmul (4, -4) (wconv e31 e51 n) +
    wmul (0, -12) (wconv e31 e53 n)

def combB (e11 e13 e31 e33 e51 e53 : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  wmul (21, 21) (wconv e11 e53 n) + wmul (0, -21) (wconv e13 e51 n) +
    wmul (-12, 0) (wconv e31 e33 n)

def combW (a b da db : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ := wconv b da n - wconv a db n

def combR (w2a a6b a3b4 b7 : ℕ → ℤ × ℤ) (n : ℕ) : ℤ × ℤ :=
  wmul (-84015792, 0) (w2a n) -
    (wmul (-12, -36) (a6b n) + wmul (69, 0) (a3b4 n) + wmul (24, 36) (b7 n))

theorem chk_e11 : ∀ n < 113, tabE 1 1 n = gd le11 n := by decide +kernel
theorem chk_e13 : ∀ n < 113, tabE 1 3 n = gd le13 n := by decide +kernel
theorem chk_e31 : ∀ n < 113, tabE 3 1 n = gd le31 n := by decide +kernel
theorem chk_e33 : ∀ n < 113, tabE 3 3 n = gd le33 n := by decide +kernel
theorem chk_e51 : ∀ n < 113, tabE 5 1 n = gd le51 n := by decide +kernel
theorem chk_e53 : ∀ n < 113, tabE 5 3 n = gd le53 n := by decide +kernel

theorem chk_A : ∀ n < 113,
    combA (gd le11) (gd le13) (gd le31) (gd le51) (gd le53) n = gd lA n := by decide +kernel
theorem chk_B : ∀ n < 113,
    combB (gd le11) (gd le13) (gd le31) (gd le33) (gd le51) (gd le53) n = gd lB n := by
  decide +kernel
theorem chk_DA : ∀ n < 113, wder (gd lA) n = gd lDA n := by decide +kernel
theorem chk_DB : ∀ n < 113, wder (gd lB) n = gd lDB n := by decide +kernel
theorem chk_W : ∀ n < 113, combW (gd lA) (gd lB) (gd lDA) (gd lDB) n = gd lW n := by
  decide +kernel
theorem chk_W2 : ∀ n < 113, wconv (gd lW) (gd lW) n = gd lW2 n := by decide +kernel
theorem chk_W2A : ∀ n < 113, wconv (gd lW2) (gd lA) n = gd lW2A n := by decide +kernel
theorem chk_A2 : ∀ n < 113, wconv (gd lA) (gd lA) n = gd lA2 n := by decide +kernel
theorem chk_A3 : ∀ n < 113, wconv (gd lA2) (gd lA) n = gd lA3 n := by decide +kernel
theorem chk_A6 : ∀ n < 113, wconv (gd lA3) (gd lA3) n = gd lA6 n := by decide +kernel
theorem chk_A6B : ∀ n < 113, wconv (gd lA6) (gd lB) n = gd lA6B n := by decide +kernel
theorem chk_B2 : ∀ n < 113, wconv (gd lB) (gd lB) n = gd lB2 n := by decide +kernel
theorem chk_B3 : ∀ n < 113, wconv (gd lB2) (gd lB) n = gd lB3 n := by decide +kernel
theorem chk_B4 : ∀ n < 113, wconv (gd lB2) (gd lB2) n = gd lB4 n := by decide +kernel
theorem chk_B7 : ∀ n < 113, wconv (gd lB4) (gd lB3) n = gd lB7 n := by decide +kernel
theorem chk_A3B4 : ∀ n < 113, wconv (gd lA3) (gd lB4) n = gd lA3B4 n := by decide +kernel
theorem chk_R : ∀ n < 113,
    combR (gd lW2A) (gd lA6B) (gd lA3B4) (gd lB7) n = 0 := by decide +kernel

end Paper60.L21

#print axioms Paper60.L21.chk_R
#print axioms Paper60.L21.chk_A3B4
