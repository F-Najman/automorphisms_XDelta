import Paper60.FullScanWork.Checker

/-! # Kernel-evaluable checker for the small primes `2, 3, 5, 7` (phase S)

A small-prime entry `SEnt` carries enclosures of `log p`, of `r = √p` (`√8` for `p = 2`), a
factor `M ≥ max(1, sup_e θ(p,e))`, and records `SRec` for `e = 1, …, 59`:
* `kLo, kHi` enclose `κ(p,e)`;
* `tth ≥ sup_{e' > e} θ(p,e')`;
* `ta ≥ 2·p^{-⌈(e+1)/2⌉}`, which dominates `2/ψ(p^{e'})` and `ν(p^{e'})/ψ(p^{e'})`, `e' > e`.

`chkS R s orc` returns the summary `(count, max)` of the multipliers `m > 1` whose primes lie
in `R ∪ [11, ∞)` with `G(x m) ≥ 1`.  The large-prime parts are read from an oracle list of
pairs `(state, chkL result)`; each oracle entry is certified separately by a kernel run of
`chkL` (see `OracleOK`), so the order of the oracle does not matter for soundness. -/

namespace Paper60.FullScanWork.CheckerS
open Paper60.FullScanWork.Defs Paper60.FullScanWork.Checker

structure SRec where
  kLo : Nat
  kHi : Nat
  tth : Nat
  ta : Nat
deriving Repr, Inhabited

structure SEnt where
  p : Nat
  lgLo : Nat
  lgHi : Nat
  sqLo : Nat
  sqHi : Nat
  M : Nat
  recs : List SRec
deriving Repr, Inhabited

/-- The fields used by `child`. -/
def toPEnt (d : SEnt) : PEnt :=
  { q := d.p, lgLo := d.lgLo, lgHi := d.lgHi, sqLo := d.sqLo, sqHi := d.sqHi, ks := [],
    tq := 0, aq := 0 }

def sfOf : List SEnt → Nat
  | [] => S
  | d :: ds => mulHi d.M (sfOf ds)

/-- Upper bound for `G(y m)` over the whole subtree of `y`. -/
def pruneB (s : St) (sf : Nat) : Nat :=
  mulHi (mulHi (mulHi cHi s.Lhi) s.Khi) sf + 7 * s.Ahi + 6 * s.Bhi

/-- Upper bound for `G(x p^{e'} m)` over all `e' > e`. -/
def stopB (s : St) (sf : Nat) (r : SRec) : Nat :=
  mulHi (mulHi (mulHi (mulHi cHi s.Khi) s.Lhi) r.tth) sf + mulHi (7 * s.Ahi + 6 * s.Bhi) r.ta

/-- Summary of `q^e · M` (without the multiplier `1`). -/
def shift (qe : Nat) (a : Nat × Nat) : Nat × Nat := (a.1, qe * a.2)

def stBeq (s t : St) : Bool :=
  s.Llo == t.Llo && s.Lhi == t.Lhi && s.Klo == t.Klo && s.Khi == t.Khi &&
    s.Alo == t.Alo && s.Ahi == t.Ahi && s.Blo == t.Blo && s.Bhi == t.Bhi

abbrev Orc := List (St × (Nat × Nat))

def popOrc (s : St) : Orc → Option ((Nat × Nat) × Orc)
  | [] => none
  | o :: os => if stBeq o.1 s then some (o.2, os) else none

/-- Continue the exponent loop unless the tail bound `stop` already holds. -/
def finS (stop : Bool) (next : Orc → Option ((Nat × Nat) × Orc)) (acc : Nat × Nat) (o : Orc) :
    Option ((Nat × Nat) × Orc) :=
  if stop then some (acc, o) else
  match next o with
  | none => none
  | some (b, o2) => some (comb acc b, o2)

/-- Summary of the layer `p^e · M0(x p^e)` from the child result. -/
def layerRes (rec : St → Orc → Option ((Nat × Nat) × Orc)) (c : St) (sf qe : Nat) (orc : Orc) :
    Option ((Nat × Nat) × Orc) :=
  if pruneB c sf < S then some ((0, 0), orc)
  else
    match rec c orc with
    | none => none
    | some (a, o) =>
      if S ≤ gLo c then some (lift qe a, o)
      else if gHi c < S then some (shift qe a, o)
      else none

/-- One exponent `e` with record `r`; `next` continues with `e+1`.  (The recursive calls of
`expS` and `chkS` only appear as arguments of these non-recursive steps, which keeps the
kernel check of their equation lemmas cheap.) -/
def expStepG (lay : Orc → Option ((Nat × Nat) × Orc)) (stop : Bool)
    (next : Orc → Option ((Nat × Nat) × Orc)) (orc : Orc) : Option ((Nat × Nat) × Orc) :=
  match lay orc with
  | none => none
  | some (acc, o) => finS stop next acc o

def expStep (rec : St → Orc → Option ((Nat × Nat) × Orc)) (s : St) (d : SEnt) (sf e : Nat)
    (r : SRec) (next : Orc → Option ((Nat × Nat) × Orc)) (orc : Orc) : Option ((Nat × Nat) × Orc) :=
  expStepG (layerRes rec (child s (toPEnt d) e (r.kLo, r.kHi)) sf (d.p ^ e))
    (decide (stopB s sf r < S)) next orc

def expS (rec : St → Orc → Option ((Nat × Nat) × Orc)) (s : St) (d : SEnt) (sf : Nat) :
    Nat → List SRec → Orc → Option ((Nat × Nat) × Orc)
  | _, [], _ => none
  | e, r :: rs, orc => expStep rec s d sf e r (expS rec s d sf (e+1) rs) orc

def chkStep (res : Option ((Nat × Nat) × Orc)) (rest : Orc → Option ((Nat × Nat) × Orc)) :
    Option ((Nat × Nat) × Orc) :=
  match res with
  | none => none
  | some (a, o) =>
    match rest o with
    | none => none
    | some (b, o2) => some (comb a b, o2)

def chkS : List SEnt → St → Orc → Option ((Nat × Nat) × Orc)
  | [], s, orc => if gHi s < S then some ((0, 0), orc) else popOrc s orc
  | d :: ds, s, orc =>
    chkStep (expS (fun c o => chkS ds c o) s d (sfOf ds) 1 d.recs orc) (fun o => chkS ds s o)

/-! ### Unfolding lemmas (stated here, with the core instances used by the definitions) -/

theorem finS_cases {stop : Bool} {next : Orc → Option ((Nat × Nat) × Orc)} {acc : Nat × Nat}
    {o : Orc} {res : (Nat × Nat) × Orc} (h : finS stop next acc o = some res) :
    (stop = true ∧ res = (acc, o)) ∨
      (stop = false ∧ ∃ b o2, next o = some (b, o2) ∧ res = (comb acc b, o2)) := by
  cases stop with
  | true =>
    left
    refine ⟨rfl, ?_⟩
    have e1 : finS true next acc o = some (acc, o) := rfl
    rw [e1] at h
    injection h with h
    exact h.symm
  | false =>
    right
    refine ⟨rfl, ?_⟩
    cases hn : next o with
    | none =>
      have e1 : finS false next acc o = none := by simp [finS, hn]
      rw [e1] at h
      cases h
    | some q =>
      obtain ⟨b, o2⟩ := q
      have e1 : finS false next acc o = some (comb acc b, o2) := by simp [finS, hn]
      rw [e1] at h
      injection h with h
      exact ⟨b, o2, rfl, h.symm⟩

theorem expStepG_cases {lay : Orc → Option ((Nat × Nat) × Orc)} {stop : Bool}
    {next : Orc → Option ((Nat × Nat) × Orc)} {orc : Orc} {res : (Nat × Nat) × Orc}
    (h : expStepG lay stop next orc = some res) :
    ∃ acc o, lay orc = some (acc, o) ∧ finS stop next acc o = some res := by
  unfold expStepG at h
  cases hl : lay orc with
  | none => rw [hl] at h; cases h
  | some q =>
    obtain ⟨acc, o⟩ := q
    rw [hl] at h
    exact ⟨acc, o, rfl, h⟩

theorem expStep_cases {rec : St → Orc → Option ((Nat × Nat) × Orc)} {s : St} {d : SEnt}
    {sf e : Nat} {r : SRec} {next : Orc → Option ((Nat × Nat) × Orc)} {orc : Orc}
    {res : (Nat × Nat) × Orc} (h : expStep rec s d sf e r next orc = some res) :
    ∃ acc o, layerRes rec (child s (toPEnt d) e (r.kLo, r.kHi)) sf (d.p ^ e) orc = some (acc, o) ∧
      finS (decide (stopB s sf r < S)) next acc o = some res :=
  expStepG_cases h

theorem chkStep_cases {res : Option ((Nat × Nat) × Orc)} {rest : Orc → Option ((Nat × Nat) × Orc)}
    {c : Nat × Nat} {o2 : Orc} (h : chkStep res rest = some (c, o2)) :
    ∃ a o b, res = some (a, o) ∧ rest o = some (b, o2) ∧ c = comb a b := by
  unfold chkStep at h
  cases hres : res with
  | none => rw [hres] at h; cases h
  | some q =>
    obtain ⟨a, o⟩ := q
    rw [hres] at h
    cases hr : rest o with
    | none => simp only [hr] at h; cases h
    | some q' =>
      obtain ⟨b, o'⟩ := q'
      simp only [hr, Option.some.injEq, Prod.mk.injEq] at h
      cases h.1
      cases h.2
      exact ⟨a, o, b, rfl, hr, rfl⟩

theorem expS_nil_eq {rec : St → Orc → Option ((Nat × Nat) × Orc)} {s : St} {d : SEnt}
    {sf e : Nat} {orc : Orc} : expS rec s d sf e [] orc = none := rfl

theorem expS_cons_eq {rec : St → Orc → Option ((Nat × Nat) × Orc)} {s : St} {d : SEnt}
    {sf e : Nat} {r : SRec} {rs : List SRec} {orc : Orc} :
    expS rec s d sf e (r :: rs) orc = expStep rec s d sf e r (expS rec s d sf (e+1) rs) orc := rfl

theorem chkS_nil_eq {s : St} {orc : Orc} :
    chkS [] s orc = if gHi s < S then some ((0, 0), orc) else popOrc s orc := rfl

theorem chkS_cons_eq {d : SEnt} {ds : List SEnt} {s : St} {orc : Orc} :
    chkS (d :: ds) s orc =
      chkStep (expS (fun c o => chkS ds c o) s d (sfOf ds) 1 d.recs orc) (fun o => chkS ds s o) :=
  rfl

/-! ## Verification of the small-prime entries -/

/-- Upper bound of `θ(p,e) = κ(p,e)(1 + e log p / 2)`. -/
def thHi (kHi lgHi e : Nat) : Nat := mulHi kHi (S + divHi (e * lgHi) 2)

/-- Tail constants beyond `e = 59`: `θ(2,e) ≤ 23/10^5`, `θ(p,e) ≤ 1/10^8` for odd `p ≤ 7`. -/
def tailConst (p : Nat) : Nat := if p = 2 then divHi (23 * S) 100000 else divHi S 100000000

/-- The tail bounds of the records (the `κ` enclosures are checked by `kapOK`). -/
def recsOK (d : SEnt) : Nat → List SRec → Bool
  | _, [] => true
  | e, [r] => tailConst d.p ≤ r.tth && 2 * S ≤ r.ta * d.p ^ ((e + 2) / 2)
  | e, r :: r' :: rs => thHi r'.kHi d.lgHi (e+1) ≤ r.tth && r'.tth ≤ r.tth &&
      2 * S ≤ r.ta * d.p ^ ((e + 2) / 2) && recsOK d (e+1) (r' :: rs)

/-- The record with index `i` (exponent `i+1`) encloses `κ(p, i+1)`.  These are the expensive
checks; `kapAll d a n` covers the indices `a, …, a+n-1` and is evaluated in shards. -/
def kapOK (d : SEnt) (i : Nat) : Bool :=
  match d.recs[i]? with
  | some r => (r.kLo, r.kHi) == kappaEnc d.p (i+1) d.sqLo d.sqHi
  | none => false

def kapAll (d : SEnt) (a n : Nat) : Bool := (List.range' a n).all (kapOK d)

def sentOK (d : SEnt) : Bool :=
  (d.p == 2 || d.p == 3 || d.p == 5 || d.p == 7) && logLoOK d.p d.lgLo && logHiOK d.p d.lgHi &&
    sqrtOK (if d.p = 2 then 8 else d.p) d.sqLo d.sqHi && d.recs.length == 59 &&
    recsOK d 1 d.recs &&
    match d.recs with
    | [] => false
    | r :: _ => S ≤ d.M && thHi r.kHi d.lgHi 1 ≤ d.M && r.tth ≤ d.M

/-- The four entries must be the distinct primes `2 < 3 < 5 < 7` in this order. -/
def smallOK (R : List SEnt) : Bool :=
  R.map SEnt.p == [2, 3, 5, 7] && R.all sentOK

end Paper60.FullScanWork.CheckerS
