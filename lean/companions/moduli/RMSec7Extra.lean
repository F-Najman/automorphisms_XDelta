import RMSec7Levels

/-! # RMSec7Extra: the numerical step in the proof of Lemma 7.2 a) (r2)

main.tex l. 545: "For $\ell=13$ we have $7\psi(2310)=48384>1600\cdot 14$". (paper's statement; `2310` is
the product of the primes below 13, whose smallest non-divisor is 13)
-/

namespace Paper60.RMSec7
open Paper60.Levels

theorem lemma72_2310 :
    7 * psi 2310 = 48384 ∧ 1600 * 14 < 48384 ∧ leastMissingPrime 2310 = 13 := by
  decide +kernel

#print axioms lemma72_2310

end Paper60.RMSec7
