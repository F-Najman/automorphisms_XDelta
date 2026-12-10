import Paper60.CMScanWork.Lemma67
import Paper60.CMScanWork.WholeClass
import Paper60.Levels

/-! Real scan of Proposition 6.8 and the parity-aware integer scan of Proposition 6.9.
The reference implementations are review_dfs_interval.sage and review_cm_exact_integer.c.
All integer operations here have unbounded precision. -/
namespace Paper60.FullScanSpec
open CMScanSpec
open scoped BigOperators

def psiPP (p e : ℕ) := p^e + p^(e-1)
def cuspsPP (p e : ℕ) : ℕ :=
  ∑ j ∈ Finset.range (e+1), Nat.totient (p^(min j (e-j)))

noncomputable def G (n : ℕ) : ℝ :=
  24 / Real.pi * (Real.log n + 2) * (∏ p ∈ n.primeFactors, kappa p (n.factorization p)) +
  7 * (∏ p ∈ n.primeFactors, (2:ℝ) / psiPP p (n.factorization p)) +
  6 * (∏ p ∈ n.primeFactors, (cuspsPP p (n.factorization p) : ℝ) / psiPP p (n.factorization p))

def candidates : Set ℕ := {n | 2 ≤ n ∧ 1 ≤ G n}

def threshold12 (n : ℕ) : ℤ :=
  let nu2 := if 4 ∣ n then 0 else ∏ p ∈ n.primeFactors,
    if p = 2 then 1 else if p % 4 = 1 then 2 else 0
  let nu3 := if 9 ∣ n then 0 else ∏ p ∈ n.primeFactors,
    if p = 3 then 1 else if p % 3 = 1 then 2 else 0
  (Levels.psi n : ℤ) - 3 * (nu2 : ℕ) - 4 * (nu3 : ℕ) -
    6 * (∏ p ∈ n.primeFactors, (cuspsPP p (n.factorization p) : ℤ))

def localType (p e c : ℕ) : Prop :=
  if p = 2 then (c%2,c/2) ∈ twoTypes e
  else (c/2, decide (c%2 = 1)) ∈ oddTypes p e

/-- b is true for odd local parity. The nonquadratic conductor-one type at 5 is odd. -/
def parityAllowed (p c : ℕ) (b : Bool) : Prop :=
  if p = 2 then b = decide (c%2 = 1)
  else if c = 0 then b = false
  else if c = 3 then b = decide (p%4 = 3)
  else if c = 2 ∧ p = 5 then b = true else True

def evenSelection (n : ℕ) (c : ℕ → ℕ) : Prop :=
  (∀ p ∈ n.primeFactors, localType p (n.factorization p) (c p)) ∧
  ∃ b : ℕ → Bool, (∀ p ∈ n.primeFactors, parityAllowed p (c p) (b p)) ∧
    (∑ p ∈ n.primeFactors, (b p).toNat) % 2 = 0

def splitAt (p D : ℕ) : Splitting :=
  if p ∣ D then .ram else if p = 2 then (if D%8 = 7 then .split else .inert)
  else if (p - D%p)^((p-1)/2) % p = 1 then .split else .inert

def conductorCutoff (p D c : ℕ) : ℕ :=
  let a := c/2
  if p = 2 then
    if D%8 = 0 then twistEight (c%2) a (if D/8%4 = 1 then 1 else 0)
    else if D%4 = 0 then condTwo ((c%2+1)%2) a else condTwo (c%2) a
  else if p ∣ D then (if c%2 = 1 then 0 else max a 1) else a

def norms (t : Splitting) (x y : ℕ) : ℕ × ℕ := match t with
  | .split => (max x y,x+y)
  | .inert => (x,2*x)
  | .ram => ((x+1)/2,x)

def ratio (p : ℕ) (t : Splitting) (x y : ℕ) : ℕ := match t with
  | .split => Nat.totient (p^(min x y))
  | .inert => rho p x .inert
  | .ram => p^(x/2)

def mobiusSign (n : ℕ) : ℤ := if n%2 = 0 then 1 else -1

/-- Inclusion-exclusion over the square-free steps in the prime ideals above p. -/
def localExact (p : ℕ) (t : Splitting) (x y s : ℕ) (corr : Bool) : ℤ :=
  ∑ dx ∈ Finset.range 2, ∑ dy ∈ Finset.range (if t = .split then 2 else 1),
    let i := x-dx
    let j := y-dy
    let v := norms t i j
    let dividesTwo := if p ≠ 2 then i = 0 ∧ j = 0 else
      v.2 ≤ 1 ∨ (t = .split ∧ i = 1 ∧ j = 1) ∨ (t = .inert ∧ i = 1) ∨ (t = .ram ∧ i = 2)
    if dx ≤ x ∧ dy ≤ y ∧ s ≤ v.1 ∧ (corr = false ∨ dividesTwo)
    then mobiusSign (dx+dy) * (ratio p t i j : ℤ) else 0

def localWeighted (p e D c : ℕ) (corr : Bool) : ℤ :=
  let t := splitAt p D
  let δ := D.factorization p
  let s := conductorCutoff p D c
  ∑ x ∈ Finset.range (e+1), ∑ y ∈ Finset.range (if t = .split then e+1 else 1),
    let m := (norms t x y).2
    if δ+m ≤ e then (e-δ-m+1 : ℕ) * localExact p t x y s corr else 0

noncomputable def score (n : ℕ) (c : ℕ → ℕ) : ℤ := by
  classical
  exact ∑ D ∈ n.divisors.filter (fun D : ℕ => Int.IsFundamentalDiscr (-(D:ℤ))),
    (classBound D : ℤ) * ((∏ p ∈ n.primeFactors, localWeighted p (n.factorization p) D (c p) false) -
      (if D > 4 then ∏ p ∈ n.primeFactors, localWeighted p (n.factorization p) D (c p) true else 0))

/-- Uncorrected sum from the displayed B(χ) formula, using exact field class numbers. -/
noncomputable def paperScore (n : ℕ) (c : ℕ → ℕ) : ℤ := by
  classical
  exact ∑ D ∈ n.divisors.filter (fun D : ℕ => Int.IsFundamentalDiscr (-(D:ℤ))),
    ((TauCeti.primitiveReducedForms D).card : ℤ) *
      ∏ p ∈ n.primeFactors, localWeighted p (n.factorization p) D (c p) false

def flagged (n : ℕ) : Prop :=
  threshold12 n ≤ 0 ∨ ∃ c, evenSelection n c ∧ threshold12 n ≤ 24 * score n c

namespace Goal
abbrev Product : Prop := ∀ n : ℕ, 2 ≤ n →
  Real.log n + 2 ≤ 2 * ∏ p ∈ n.primeFactors, (1 + n.factorization p * Real.log p / 2)
abbrev SmallFactors : Prop := ∀ p e : ℕ, p.Prime → p < 11 → 1 ≤ e → e < 60 →
  theta p e < (if p=2 then 3786/1000 else if p=3 then 2491/1000 else if p=5 then 1454/1000 else 1146/1000)
abbrev Tails : Prop := ∀ n ∈ candidates, ∀ p ∈ n.primeFactors,
  n.factorization p < 60 ∧ (11 ≤ p → p^(n.factorization p) ≤ 10^40)
abbrev Finite : Prop := candidates.Finite
abbrev PrimePrune : Prop := ∀ n q r : ℕ, 0 < n → q.Prime → r.Prime → 11 ≤ q → q ≤ r →
  ¬ q ∣ n → ¬ r ∣ n → G (n*r) ≤ G (n*q)
abbrev PowerPrune : Prop := ∀ n q e : ℕ, 0 < n → q.Prime → 11 ≤ q → ¬ q ∣ n → 1 ≤ e →
  G (n*q^e) ≤ G (n*q)
abbrev Full68 : Prop := ∃ S : Finset ℕ, (∀ n, n ∈ S ↔ n ∈ candidates) ∧
  S.card = 2370285 ∧ IsGreatest (↑S : Set ℕ) 266378112000
abbrev DiscCoverage : Prop := ∀ (n D : ℕ) (_hn : 0 < n),
  (D ∣ n ∧ Int.IsFundamentalDiscr (-(D:ℤ)) ∧ 0 < D) ↔
  ∃ d : ℕ, d ∣ n ∧ Odd d ∧ Squarefree d ∧
    ((D=d ∧ d%4=3) ∨ (D=4*d ∧ d%4=1 ∧ 4 ∣ n) ∨ (D=8*d ∧ 8 ∣ n))
abbrev MaximumWitness : Prop := 266378112000 ∈ candidates
abbrev LocalPositive : Prop := ∀ n p D c : ℕ, 0 < n → p ∈ n.primeFactors → D ∣ n →
  Int.IsFundamentalDiscr (-(D:ℤ)) → localType p (n.factorization p) c →
    0 ≤ localWeighted p (n.factorization p) D c false
abbrev ClassFast : Prop := ∀ D : ℕ, 3 ≤ D → D ≤ 10^7 → Int.IsFundamentalDiscr (-(D:ℤ)) →
  classBound D = (TauCeti.primitiveReducedForms D).card
abbrev Prefix69 : Prop := ∀ n : ℕ, 200 < n → n ≤ 500 →
  (n ∈ candidates ∧ flagged n ↔ n ∈ Levels.exactLevels)
abbrev UnitParity : Prop := ∀ n D : ℕ, 2 ≤ n → D ∣ n → 4 < D →
  Int.IsFundamentalDiscr (-(D:ℤ)) → ∀ c, evenSelection n c →
    (∏ p ∈ n.primeFactors, localWeighted p (n.factorization p) D (c p) true) = 0
abbrev ScoreSound : Prop := ∀ n : ℕ, 2 ≤ n → ∀ c, evenSelection n c → paperScore n c ≤ score n c
abbrev Global69Bound : Prop := ∀ (n : ℕ) [NeZero n], 200 < n → n ∉ Levels.exactLevels →
  ∀ c, evenSelection n c →
    2 * paperScore n c + 1 < (Analytic.genus (CongruenceSubgroup.Gamma0 n) : ℤ)
abbrev Full69Scan : Prop := ∀ n : ℕ, 200 < n →
  (n ∈ candidates ∧ flagged n ↔ n ∈ Levels.exactLevels)
abbrev All134 : Prop := ∃ F : Finset ℕ, (∀ n, n ∈ F ↔ n ∈ candidates ∧ flagged n) ∧ F.card = 134
end Goal
end Paper60.FullScanSpec
