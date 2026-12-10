/-! # Computable local data for the Proposition 6.8 scan

Plain `Nat` versions of the local sums `CMScanSpec.localSum`, the local maxima `lam`
(as lists of pairs `(u, v)` meaning `u + √p·v`, resp. `u + √8·v` at `p = 2`) and the
cusp counts `cuspsPP`.  Nothing here imports Mathlib: these definitions are used both by
the generator (`lake env lean --run`) and by kernel-checked certificates.  The
equalities with the frozen specifications are proved in `DefsSpec.lean`.

Splitting types are encoded as `0 = split`, `1 = inert`, `2 = ram`. -/

namespace Paper60.FullScanWork.Defs

/-- `sumTo n f = f 0 + ⋯ + f (n-1)`. -/
def sumTo : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | n+1, f => sumTo n f + f n

def rhoF (p i t : Nat) : Nat :=
  match i with
  | 0 => 1
  | k+1 => if t = 0 then p^k*(p-1) else if t = 1 then p^k*(p+1) else p^(k+1)

def multF (j t : Nat) : Nat :=
  match j with
  | 0 => 1
  | j+1 => if t = 0 then 2 else if t = 2 ∧ j = 0 then 1 else 0

def localSumF (p e δ t s : Nat) : Nat :=
  sumTo (e/2+1) fun i => sumTo (e+1) fun j =>
    if δ+2*i+j ≤ e ∧ s ≤ i+j then rhoF p i t * multF j t * (e-δ-2*i-j+1) else 0

def unramF (p e s : Nat) : Nat := max (localSumF p e 0 0 s) (localSumF p e 0 1 s)

def oddTypesF (p e : Nat) : List (Nat × Bool) :=
  [(0,false)] ++ (if 0 < e then [(1,true)] else []) ++
    (if 3 < p ∧ 0 < e then [(1,false)] else []) ++
    ((List.range (e-1)).map fun i => (i+2,false))

/-- Pairs `(u,v)` with `oddTerm p e a quad = u + √p · v`. -/
def oddPairs (p e : Nat) : List (Nat × Nat) :=
  (oddTypesF p e).map fun t =>
    (unramF p e t.1, localSumF p e 1 2 (if t.2 then 0 else max t.1 1))

def twoTypesF (e : Nat) : List (Nat × Nat) :=
  [(0,0)] ++ (if 2 ≤ e then [(1,0)] else []) ++
    ((List.range (e-2)).flatMap fun i => [(0,i+1),(1,i+1)])

def condTwoF (u k : Nat) : Nat := if k = 0 then 2*u else k+2

def twistEightF (u k sign : Nat) : Nat :=
  if k = 0 then 3 else if k = 1 then 2*((u+sign)%2) else k+2

def twoAF (e u k : Nat) : Nat :=
  unramF 2 e (condTwoF u k) +
    (if 2 ≤ e then 2 * localSumF 2 e 2 2 (condTwoF ((u+1)%2) k) else 0)

def twoCF (e u k : Nat) : Nat :=
  if 3 ≤ e then
    max (localSumF 2 e 3 2 (twistEightF u k 0)) (localSumF 2 e 3 2 (twistEightF u k 1))
  else 0

/-- Pairs `(u,v)` with `twoTerm e u k = u + √8 · v`. -/
def twoPairs (e : Nat) : List (Nat × Nat) :=
  (twoTypesF e).map fun t => (twoAF e t.1 t.2, twoCF e t.1 t.2)

/-- `lam p e = max (u + r·v)` over these pairs, `r = √8` if `p = 2` and `r = √p` otherwise. -/
def lamPairs (p e : Nat) : List (Nat × Nat) :=
  if p = 2 then twoPairs e else oddPairs p e

/-- Closed form of `cuspsPP p e`. -/
def cuspsF (p e : Nat) : Nat :=
  if e = 0 then 1 else if e % 2 = 1 then 2 * p^(e/2) else p^(e/2) + p^(e/2-1)

def psiF (p e : Nat) : Nat := p^e + p^(e-1)

end Paper60.FullScanWork.Defs
