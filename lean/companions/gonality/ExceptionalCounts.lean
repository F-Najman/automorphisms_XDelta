import Mathlib.Tactic

/-!
Weight-two specialization of the arithmetic side of Popa, Theorem 3 and
Remark 3.8 (arXiv:1706.02691), for indices prime to the level. This file checks
the arithmetic expression. Identifying it with the Hecke trace and applying
Eichler–Shimura to the smooth reduction are separate inputs.
-/

namespace Paper60.ExceptionalCounts

private def sumInt (xs : List ℤ) := xs.foldl (· + ·) 0

private def levels (N : ℕ) : List (ℕ × ℕ) :=
  [(2, if N == 1260 then 2 else 1), (3, if N == 1050 then 1 else 2),
    (5, if N == 1050 then 2 else 1), (7, 1)]

private def psiPrimePower (p a : ℕ) : ℕ :=
  if a == 0 then 1 else p ^ (a - 1) * (p + 1)

private def psi (N : ℕ) : ℕ :=
  ((levels N).map fun (p, a) => psiPrimePower p a).prod

private def divisors (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter (fun d => n % d == 0)

private def quadraticLocal (D p x : ℕ) : ℤ :=
  if D % p != 0 then 1
  else if x % p == 0 then 0
  else if (List.range p).any (fun y => y * y % p == x % p) then 1 else -1

private def character (D x : ℕ) : ℤ :=
  ([3, 5, 7].map fun p => quadraticLocal D p x).prod

/-- Six times the Hurwitz class number. Enumerate reduced forms of
discriminant `-m` with the conventional tie-breaking rule. -/
private def hurwitzSix (m : ℕ) : ℤ :=
  sumInt <| (List.range' 1 (Nat.sqrt (m / 3))).map fun a =>
    sumInt <| (List.range (2 * a + 1)).map fun i =>
      let b : ℤ := (i : ℤ) - a
      let numerator := m + b.natAbs ^ 2
      let c := numerator / (4 * a)
      if numerator % (4 * a) != 0 || c < a ||
          ((b.natAbs == a || a == c) && b < 0) then 0
      else if b.natAbs == a && a == c then 2
      else if b == 0 && a == c then 3
      else 6

/-- The factor of the sum over roots at a prime power in Popa (2.18). -/
private def localRoots (D p a i : ℕ) (t : ℤ) (n : ℕ) : ℤ :=
  (psiPrimePower p a / psiPrimePower p (a - i) : ℕ) *
    sumInt ((List.range (p ^ a)).map fun x =>
      if x % p != 0 && ((x : ℤ)^2 - t * x + n) % (p ^ (a + i) : ℕ) == 0 then
        quadraticLocal D p x
      else 0)

private def ellipticFactor (N D u : ℕ) (t : ℤ) (n : ℕ) : ℤ :=
  ((levels N).map fun (p, a) =>
    let i := if u % (p ^ 2) == 0 then 2 else if u % p == 0 then 1 else 0
    localRoots D p a i t n - if i == 0 then 0 else localRoots D p a (i - 1) t n).prod

private def ellipticSix (N D n : ℕ) : ℤ :=
  let bound := Nat.sqrt (4 * n)
  sumInt <| (List.range (2 * bound + 1)).map fun i =>
    let t : ℤ := (i : ℤ) - bound
    let m := 4 * n - t.natAbs ^ 2
    if m == 0 then 0
    else
      sumInt ((divisors N).map fun u =>
        if m % (u ^ 2) == 0 then
          hurwitzSix (m / (u ^ 2)) * ellipticFactor N D u t n
        else 0)

private def phi (n : ℕ) : ℕ :=
  ((List.range n).filter fun x => Nat.gcd x n == 1).length

private def cuspTerm (N D a d : ℕ) : ℤ :=
  sumInt <| (divisors N).map fun r =>
    let g := Nat.gcd r (N / r)
    if N / D % g == 0 && (a : ℤ) % g == (d : ℤ) % g then
      (phi g : ℕ) * (([3, 5, 7].map fun p =>
        quadraticLocal D p (if r % p == 0 then a else d)).prod)
    else 0

/-- Twelve times the arithmetic side of the trace formula. -/
def scaledTrace (N D n : ℕ) : ℤ :=
  let s := Nat.sqrt n
  let scalar := if s ^ 2 == n then (psi N : ℕ) * character D s else 0
  let cusps := sumInt <| (divisors n).map fun a =>
    (min a (n / a) : ℕ) * cuspTerm N D a (n / a)
  let weightTwo : ℤ := if D == 1 then 12 * Int.ofNat ((divisors n).foldl (· + ·) 0) else 0
  scalar - ellipticSix N D n - 6 * cusps + weightTwo

private def trace (N D n : ℕ) : ℤ := scaledTrace N D n / 12

/-- The arithmetic prediction for Frobenius agreement with the identity
(`twisted = false`) or the nontrivial diamond involution (`twisted = true`). -/
def predictedAgreementSq (N D p : ℕ) (twisted : Bool := false) : ℤ :=
  let base := (p : ℤ)^2 + 1 + p * trace N 1 1 - trace N 1 (p ^ 2)
  let extra := if D == 1 then 0 else p * character D p * trace N D 1 - trace N D (p ^ 2)
  if twisted then base - extra else base + extra

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem counts_eleven :
    ([(630, 1), (630, 5), (630, 21), (630, 105), (1050, 1), (1260, 1)].map
      fun (N, D) => predictedAgreementSq N D 11) = [1472, 2944, 64, 64, 2560, 2928] := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem diamond_agreement_eleven :
    ([5, 21, 105].map fun D => predictedAgreementSq 630 D 11 true) =
      [0, 2880, 2880] := by
  decide +kernel

/-- At the least good prime, the arithmetic counts clear the strict threshold
precisely for the identity on the conductor-five cover. -/
theorem threshold_eleven :
    ([5, 21, 105].map fun D => decide (24 * (11 ^ 2 + 1) < predictedAgreementSq 630 D 11))
      = [true, false, false] ∧
    ¬24 * (11 ^ 2 + 1) < predictedAgreementSq 1050 1 11 ∧
    predictedAgreementSq 1260 1 11 = 24 * (11 ^ 2 + 1) := by
  have values := counts_eleven
  simp only [List.map_cons, List.map_nil, List.cons.injEq, and_true] at values
  obtain ⟨_, h5, h21, h105, h1050, h1260⟩ := values
  simp [h5, h21, h105, h1050, h1260]

#print axioms counts_eleven
#print axioms diamond_agreement_eleven
#print axioms threshold_eleven

end Paper60.ExceptionalCounts
