import Paper60.OpusBases.Euler40
import Paper60.OpusBases.Rel40Data

/-! Kernel checks of the level-40 coefficient tables below `q^97` (`Rel40Data`): the jets of
`a, b, c` agree with the Euler certificates, every product table is the convolution of its
factors, and the weight-sixteen and weight-four relations vanish. -/

namespace Paper60.OpusBases.Level40

set_option maxHeartbeats 0
set_option maxRecDepth 100000

/-- Cauchy product of coefficient tables. -/
def conv (a b : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ p ∈ Finset.HasAntidiagonal.antidiagonal n, a p.1 * b p.2

def jf (n : ℕ) : ℤ := jb n + jc n
def jDf (n : ℕ) : ℤ := n * jf n
def jDg (n : ℕ) : ℤ := n * jb n

theorem jets_check : ∀ n : Fin 97,
    plusJet40 0 n = ja n ∧ plusJet40 1 n = jb n ∧ plusJet40 2 n = jc n := by
  decide +kernel

theorem W_check : ∀ n : Fin 97, conv jf jDg n - conv jb jDf n = jW n := by
  decide +kernel

theorem prod_check : ∀ n : Fin 97,
    conv jf jf n = jf2 n ∧ conv jb jb n = jg2 n ∧ conv jW jW n = jW2 n ∧
      conv jf2 jf2 n = jf4 n ∧ conv jg2 jg2 n = jg4 n ∧ conv jf4 jf2 n = jf6 n ∧
      conv jg4 jg2 n = jg6 n := by
  decide +kernel

theorem rel_check : ∀ n : Fin 97,
    conv jf2 jW2 n - (conv jg4 jg4 n + 8 * conv jg6 jf2 n - 2 * conv jg4 jf4 n +
      8 * conv jg2 jf6 n + conv jf4 jf4 n) = 0 := by
  decide +kernel

theorem conic_check : ∀ n : Fin 25,
    conv ja jf n - (2 * conv jb jc n + conv jc jc n) = 0 := by
  decide +kernel

theorem leading_check : ja 1 = 1 ∧ jb 1 = 0 ∧ jb 2 = 1 ∧ jc 1 = 1 ∧ jf 1 = 1 ∧ jf 2 = 0 := by
  decide +kernel

end Paper60.OpusBases.Level40

#print axioms Paper60.OpusBases.Level40.rel_check
