import Paper60.FullScanWork.Defs

/-! # Kernel-evaluable checker for the large-prime part of the Proposition 6.8 DFS

All reals are represented by fixed-point enclosures `lo/2^P ≤ x ≤ hi/2^P`, `P = 128`.

*Prime table.*  A `PEnt` describes a prime `q ≥ 11`:
* `lgLo, lgHi` enclose `log q`, `sqLo, sqHi` enclose `√q`;
* `ks = [κ(q,1), …, κ(q,E)]` are enclosures of `CMScanSpec.kappa q e`;
* `tq` bounds `ratioBound q (E+1) · θ(q,1)` from above;
* `aq` bounds `2·q^{-⌈(E+1)/2⌉}` from above (this dominates `2/ψ(q^e)` and `ν(q^e)/ψ(q^e)`
  for every `e ≥ E+1`).
`entOK` re-verifies all these facts with exact integer arithmetic; `tableOK` checks every
entry and that consecutive entries are consecutive primes.

*Node state.*  For a node `x` the state encloses `log x + 2`, `∏ κ`, `∏ 2/ψ`, `∏ ν/ψ`.

*DFS.*  `chkL f s T` returns the number of `m > 1` whose prime factors are all at least
the first prime of `T`, such that `G (x*m) ≥ 1`; it fails (`none`) if an enclosure
straddles `1`, a tail bound fails, or the table is exhausted before the analytic cutoff.
-/

namespace Paper60.FullScanWork.Checker
open Paper60.FullScanWork.Defs

def P : Nat := 128
def S : Nat := 2^P

/-- Floor and ceiling of fixed-point products. -/
def mulLo (a b : Nat) : Nat := a * b / S
def mulHi (a b : Nat) : Nat := (a * b + (S - 1)) / S
def divHi (a d : Nat) : Nat := (a + (d - 1)) / d

/-- `24/π`, from `3.14159265358979323846 < π < 3.14159265358979323847`. -/
def cLo : Nat := 24 * 10^20 * S / 314159265358979323847
def cHi : Nat := divHi (24 * 10^20 * S) 314159265358979323846

structure PEnt where
  q : Nat
  lgLo : Nat
  lgHi : Nat
  sqLo : Nat
  sqHi : Nat
  ks : List (Nat × Nat)
  tq : Nat
  aq : Nat
deriving Repr, Inhabited

structure St where
  Llo : Nat
  Lhi : Nat
  Klo : Nat
  Khi : Nat
  Alo : Nat
  Ahi : Nat
  Blo : Nat
  Bhi : Nat
deriving Repr, Inhabited

/-- Root state `x = 1`: `log 1 + 2 = 2`, empty products `= 1`. -/
def rootSt : St :=
  { Llo := 2*S, Lhi := 2*S, Klo := S, Khi := S, Alo := S, Ahi := S, Blo := S, Bhi := S }

/-- Child state for `x ↦ x * q^e` with `κ(q,e) ∈ [k.1, k.2]`. -/
def child (s : St) (d : PEnt) (e : Nat) (k : Nat × Nat) : St :=
  let ps := psiF d.q e
  let nu := cuspsF d.q e
  { Llo := s.Llo + e * d.lgLo, Lhi := s.Lhi + e * d.lgHi,
    Klo := mulLo s.Klo k.1, Khi := mulHi s.Khi k.2,
    Alo := s.Alo * 2 / ps, Ahi := divHi (s.Ahi * 2) ps,
    Blo := s.Blo * nu / ps, Bhi := divHi (s.Bhi * nu) ps }

def gLo (s : St) : Nat := mulLo (mulLo cLo s.Llo) s.Klo + 7 * s.Alo + 6 * s.Blo
def gHi (s : St) : Nat := mulHi (mulHi cHi s.Lhi) s.Khi + 7 * s.Ahi + 6 * s.Bhi

/-- Upper bound for `G(x·m)` over all `m > 1` with prime factors `≥ q`. -/
def crude (s : St) (d : PEnt) : Nat :=
  divHi (mulHi (mulHi (mulHi cHi s.Khi) (s.Lhi + d.lgHi)) (d.sqHi + 2 * S)) d.q +
    divHi ((7 * s.Ahi + 6 * s.Bhi) * 2) (d.q + 1)

/-- Upper bound for `G(x·q^e·m)` over all `e > E` and admissible `m`. -/
def tailB (s : St) (d : PEnt) : Nat :=
  mulHi (mulHi (mulHi cHi s.Khi) s.Lhi) d.tq + mulHi (7 * s.Ahi + 6 * s.Bhi) d.aq

/-- Summaries `(count, maximum)` of disjoint sets of multipliers (maximum `0` if empty). -/
def comb (a b : Nat × Nat) : Nat × Nat := (a.1 + b.1, max a.2 b.2)

/-- Summary of `q^e · ({1} ∪ M)` from the summary of `M`. -/
def lift (qe : Nat) (a : Nat × Nat) : Nat × Nat := (a.1 + 1, qe * max 1 a.2)

/-- Exponent loop `e, e+1, …` over the remaining enclosures `ks`. -/
def expFold (rec : St → Option (Nat × Nat)) (s : St) (d : PEnt) :
    Nat → List (Nat × Nat) → Option (Nat × Nat)
  | _, [] => if tailB s d < S then some (0, 0) else none
  | e, k :: ks =>
    let c := child s d e k
    if S ≤ gLo c then
      match rec c, expFold rec s d (e+1) ks with
      | some a, some b => some (comb (lift (d.q ^ e) a) b)
      | _, _ => none
    else if gHi c < S then expFold rec s d (e+1) ks else none

/-- The large-prime DFS: summary `(count, max)` of the multipliers `m > 1` with all prime
factors at least the first table prime and `G(x*m) ≥ 1`. -/
def chkL : Nat → St → List PEnt → Option (Nat × Nat)
  | 0, _, _ => none
  | _+1, _, [] => none
  | f+1, s, d :: ds =>
    if crude s d < S then some (0, 0) else
    match d.ks with
    | [] => none
    | k :: ks =>
      let c := child s d 1 k
      if S ≤ gLo c then
        match chkL f c ds, expFold (fun c' => chkL f c' ds) s d 2 ks, chkL f s ds with
        | some a, some b, some r => some (comb (comb (lift d.q a) b) r)
        | _, _, _ => none
      else if gHi c < S then chkL f s ds else none

/-! ## Verification of table entries -/

/-- `k` floor-squarings. -/
def sqIter : Nat → Nat → Nat
  | 0, z => z
  | k+1, z => sqIter k (z * z / S)

def logK : Nat := 64

/-- `exp(lo/S) ≤ q`, via `exp y ≤ (1 - y/N)^{-N}`, `N = 2^logK`. -/
def logLoOK (q lo : Nat) : Bool :=
  lo < S * 2^logK && S ≤ q * sqIter logK ((S * 2^logK - lo) / 2^logK)

/-- `q ≤ exp(hi/S)`, via `(1 + y/N)^N ≤ exp y`. -/
def logHiOK (q hi : Nat) : Bool :=
  q * S ≤ sqIter logK ((S * 2^logK + hi) / 2^logK)

def sqrtOK (q lo hi : Nat) : Bool := lo * lo ≤ q * S * S && q * S * S ≤ hi * hi

/-- Enclosure of `lam q e` from an enclosure of the square root `r`. -/
def lamLo (q e rlo : Nat) : Nat := (lamPairs q e).foldl (fun m uv => max m (uv.1 * S + uv.2 * rlo)) 0
def lamHi (q e rhi : Nat) : Nat := (lamPairs q e).foldl (fun m uv => max m (uv.1 * S + uv.2 * rhi)) 0

def kappaEnc (q e rlo rhi : Nat) : Nat × Nat :=
  (lamLo q e rlo / psiF q e, divHi (lamHi q e rhi) (psiF q e))

/-- `κ(q,1) = (2+√q)/(q+1)` for primes `q ≥ 5`, and the general formula otherwise. -/
def ksOK (d : PEnt) : Bool :=
  match d.ks with
  | [] => false
  | k :: ks =>
    k == ((2 * S + d.sqLo) / (d.q + 1), divHi (2 * S + d.sqHi) (d.q + 1)) &&
    ks == (List.range ks.length).map fun i => kappaEnc d.q (i+2) d.sqLo d.sqHi

/-- Upper bound of `q^{-E/2}`: `(⌈S²/sqLo⌉)^E`, rounded up. -/
def invPowHi (sqLo E : Nat) : Nat := Nat.rec S (fun _ acc => mulHi acc (divHi (S * S) sqLo)) E

/-- `tq ≥ (11/10)·a(a²+4a+1)·q^{-E/2}·κ(q,1)·(1 + log q / 2)`, `a = E+1`. -/
def tqOK (d : PEnt) : Bool :=
  let E := d.ks.length
  let a := E + 1
  match d.ks with
  | [] => false
  | k :: _ =>
    let th := mulHi k.2 (S + divHi d.lgHi 2)
    divHi (mulHi (11 * a * (a*a + 4*a + 1) * invPowHi d.sqLo E) th) 10 ≤ d.tq

def aqOK (d : PEnt) : Bool := 2 * S ≤ d.aq * d.q ^ ((d.ks.length + 2) / 2)

def entOK (d : PEnt) : Bool :=
  11 ≤ d.q && 0 < d.sqLo && logLoOK d.q d.lgLo && logHiOK d.q d.lgHi && sqrtOK d.q d.sqLo d.sqHi &&
    ksOK d && tqOK d && aqOK d

/-- Trial division by `d, d+2, …` up to `√n`; running out of fuel answers `false`. -/
def noOddFactor (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, d => if n < d * d then true else (n % d != 0) && noOddFactor n fuel (d + 2)

/-- Some `d' ∈ {d, d+2, …}` with `d'^2 ≤ n` divides `n`; running out of fuel answers `false`. -/
def hasOddFactor (n : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, d => if n < d * d then false else (n % d == 0) || hasOddFactor n fuel (d + 2)

def isPrimeB (n : Nat) : Bool :=
  2 < n && n % 2 == 1 && noOddFactor n n 3

/-- `n` is even or has an odd factor `d` with `3 ≤ d ≤ √n`. -/
def compositeB (n : Nat) : Bool := n % 2 == 0 || hasOddFactor n n 3

/-- No prime strictly between `a` and `b`; running out of fuel answers `false`. -/
def gapOK (a : Nat) : Nat → Nat → Bool
  | 0, _ => false
  | fuel+1, b => if b ≤ a + 1 then true else compositeB (b - 1) && gapOK a fuel (b - 1)

def chainOK : List PEnt → Bool
  | [] => true
  | [d] => isPrimeB d.q && entOK d
  | d :: d' :: ds => isPrimeB d.q && entOK d && d.q < d'.q && gapOK d.q d'.q d'.q &&
      chainOK (d' :: ds)

end Paper60.FullScanWork.Checker
