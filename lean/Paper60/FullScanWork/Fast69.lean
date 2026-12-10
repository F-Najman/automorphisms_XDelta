import Paper60.FullScanWork.Crude69

/-! # Fast local data for the Proposition 6.9 scan

The local factor `lwF p e D c false` depends on `D` only through its *class* at `p`:
odd `p`: `0` split, `1` inert, `2` ramified;  `p = 2`: `0` (`D ≡ 7 mod 8`), `1` (`D ≡ 3 mod 8`),
`2` (`D = 4d`), `3`/`4` (`D = 8d`, twist sign `0`/`1`). -/

namespace Paper60.FullScanWork.Fast69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Local69 Check69 Crude69 Disc69

def nCls (p : Nat) : Nat := if p = 2 then 5 else 3

def clsDelta (p cls : Nat) : Nat :=
  if p = 2 then (if cls ≤ 1 then 0 else if cls = 2 then 2 else 3) else (if cls = 2 then 1 else 0)

def clsTau (cls : Nat) : Splitting := if cls = 0 then .split else if cls = 1 then .inert else .ram

def cutC (p cls c : Nat) : Nat :=
  let a := c/2
  if p = 2 then (if cls ≤ 1 then condTwo (c%2) a else if cls = 2 then condTwo ((c%2+1)%2) a
    else twistEight (c%2) a (cls - 3))
  else if cls = 2 then (if c%2 = 1 then 0 else max a 1) else a

def lwC (p e cls c : Nat) : Int := lwCore p e (clsDelta p cls) (clsTau cls) (cutC p cls c) false

def clsOf (p D : Nat) : Nat :=
  if p = 2 then (if D % 8 = 7 then 0 else if D % 8 = 3 then 1 else if D % 8 = 4 then 2
    else if (D/8) % 4 = 1 then 4 else 3)
  else if D % p = 0 then 2 else if powMod (p - D%p) ((p-1)/2) p = 1 then 0 else 1

def maxL : List Nat → Nat
  | [] => 0
  | a :: l => max a (maxL l)

def lmVal (p e cls : Nat) : Nat := maxL ((codes p e).map fun c => (lwC p e cls c).toNat)

def lmTab (p e : Nat) : List Nat := (List.range (nCls p)).map (lmVal p e)

def getI : List Nat → Nat → Nat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: l, i+1 => getI l i

/-- Factorization with local tables. -/
abbrev FT := List (Nat × Nat × List Nat)

def prodLM : FT → Nat → Nat
  | [], _ => 1
  | t :: ts, D => getI t.2.2 (clsOf t.1 D) * prodLM ts D

def crudeSum (fsT : FT) : List Nat → Nat
  | [] => 0
  | D :: ds => formulaK D * prodLM fsT D + crudeSum fsT ds

def withTabs (fs : List (Nat × Nat)) : FT := fs.map fun pe => (pe.1, pe.2, lmTab pe.1 pe.2)

def crudeOK (n : Nat) (fs : List (Nat × Nat)) : Bool :=
  decide (24 * (crudeSum (withTabs fs) (discGen n fs) : Int) < thrF n fs)

end Paper60.FullScanWork.Fast69
