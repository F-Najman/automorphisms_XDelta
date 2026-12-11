import Paper60.Levels

/-! The integer genus threshold used in the scans of Proposition 6.9. -/

namespace Paper60.FullScanSpec

open scoped BigOperators

def cuspsPP (p e : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (e+1), Nat.totient (p^(min j (e-j)))

def threshold12 (n : ℕ) : ℤ :=
  let nu2 := if 4 ∣ n then 0 else ∏ p ∈ n.primeFactors,
    if p = 2 then 1 else if p % 4 = 1 then 2 else 0
  let nu3 := if 9 ∣ n then 0 else ∏ p ∈ n.primeFactors,
    if p = 3 then 1 else if p % 3 = 1 then 2 else 0
  (Levels.psi n : ℤ) - 3 * (nu2 : ℕ) - 4 * (nu3 : ℕ) -
    6 * (∏ p ∈ n.primeFactors, (cuspsPP p (n.factorization p) : ℤ))

end Paper60.FullScanSpec
