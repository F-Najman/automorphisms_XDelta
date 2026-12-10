import Paper60.FullScanTargets

/-! # Kernel-friendly local factors for the Proposition 6.9 scan

* `powMod` (binary exponentiation with fuel) replaces the huge power in `splitAt`;
* `vF` (valuation with fuel) replaces `D.factorization p`;
* `ratioF` replaces `Nat.totient (p^k)` by `p^(k-1)(p-1)`;
* `isum` replaces `Finset.range` sums.

`lwF_eq : localWeighted p e D c corr = lwF p e D c corr` for primes `p` and `0 < D`. -/

namespace Paper60.FullScanWork.Local69

open Paper60.CMScanSpec Paper60.FullScanSpec

/-- `isum n f = f 0 + ⋯ + f (n-1)` over `ℤ`. -/
def isum : ℕ → (ℕ → ℤ) → ℤ
  | 0, _ => 0
  | n+1, f => isum n f + f n

theorem isum_eq (n : ℕ) (f : ℕ → ℤ) : isum n f = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [isum, ih, Finset.sum_range_succ]

/-- `pmAux k b e m = b^e % m` whenever `e < 2^k`. -/
def pmAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | k+1, b, e, m =>
    if e = 0 then 1 % m else
      let r := pmAux k (b * b % m) (e / 2) m
      if e % 2 = 1 then r * b % m else r

theorem pmAux_eq : ∀ (k b e m : ℕ), e < 2 ^ k → pmAux k b e m = b ^ e % m
  | 0, b, e, m, h => by
    have : e = 0 := by simpa using h
    subst this; simp [pmAux]
  | k+1, b, e, m, h => by
    simp only [pmAux]
    by_cases he : e = 0
    · subst he; simp
    rw [if_neg he, pmAux_eq k _ _ _ (by rw [pow_succ] at h; omega)]
    have hsplit : b ^ e = (b * b) ^ (e / 2) * b ^ (e % 2) := by
      rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
    rw [hsplit, ← Nat.pow_mod]
    split_ifs with h2
    · rw [h2, pow_one, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    · have : e % 2 = 0 := by omega
      rw [this, pow_zero, mul_one]

def powMod (b e m : ℕ) : ℕ := pmAux (e + 1) b e m

theorem powMod_eq (b e m : ℕ) : powMod b e m = b ^ e % m :=
  pmAux_eq _ _ _ _ (by
    have := Nat.lt_two_pow_self (n := e)
    calc e < 2 ^ e := this
      _ ≤ 2 ^ (e+1) := Nat.pow_le_pow_right (by norm_num) (by omega))

def splitF (p D : ℕ) : Splitting :=
  if D % p = 0 then .ram else if p = 2 then (if D%8 = 7 then .split else .inert)
  else if powMod (p - D%p) ((p-1)/2) p = 1 then .split else .inert

theorem splitF_eq (p D : ℕ) : splitAt p D = splitF p D := by
  unfold splitAt splitF
  simp only [powMod_eq, Nat.dvd_iff_mod_eq_zero]

/-- Valuation with fuel. -/
def vAux : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => 0
  | k+1, p, D => if D ≠ 0 ∧ D % p = 0 then vAux k p (D / p) + 1 else 0

theorem vAux_eq {p : ℕ} (hp : p.Prime) : ∀ (k D : ℕ), D ≤ k → vAux k p D = D.factorization p
  | 0, D, h => by
    have : D = 0 := by omega
    subst this; simp [vAux]
  | k+1, D, h => by
    simp only [vAux]
    split_ifs with hc
    · obtain ⟨hD, hdv⟩ := hc
      have hdvd : p ∣ D := Nat.dvd_of_mod_eq_zero hdv
      obtain ⟨m, rfl⟩ := hdvd
      have hm : m ≠ 0 := by rintro rfl; simp at hD
      have hp1 := hp.one_lt
      rw [Nat.mul_div_cancel_left _ hp.pos, vAux_eq hp k m (by
        have : m < p * m := by nlinarith [Nat.pos_of_ne_zero hm]
        omega),
        Nat.factorization_mul hp.ne_zero hm, Finsupp.add_apply, hp.factorization_self]
      ring
    · push_neg at hc
      by_cases hD : D = 0
      · subst hD; simp
      · have : ¬ p ∣ D := fun hd => hc hD (Nat.mod_eq_zero_of_dvd hd)
        rw [Nat.factorization_eq_zero_of_not_dvd this]

def vF (p D : ℕ) : ℕ := vAux D p D

theorem vF_eq {p : ℕ} (hp : p.Prime) (D : ℕ) : vF p D = D.factorization p :=
  vAux_eq hp D D le_rfl

def ratioF (p : ℕ) (t : Splitting) (x y : ℕ) : ℕ := match t with
  | .split => if min x y = 0 then 1 else p^(min x y - 1) * (p-1)
  | .inert => rho p x .inert
  | .ram => p^(x/2)

theorem ratioF_eq {p : ℕ} (hp : p.Prime) (t : Splitting) (x y : ℕ) :
    ratio p t x y = ratioF p t x y := by
  cases t with
  | split =>
    simp only [ratio, ratioF]
    split_ifs with h
    · rw [h]; simp
    · rw [Nat.totient_prime_pow hp (by omega)]
  | inert => rfl
  | ram => rfl

def localExactF (p : ℕ) (t : Splitting) (x y s : ℕ) (corr : Bool) : ℤ :=
  isum 2 fun dx => isum (if t = .split then 2 else 1) fun dy =>
    let i := x-dx
    let j := y-dy
    let v := norms t i j
    let dividesTwo := if p ≠ 2 then i = 0 ∧ j = 0 else
      v.2 ≤ 1 ∨ (t = .split ∧ i = 1 ∧ j = 1) ∨ (t = .inert ∧ i = 1) ∨ (t = .ram ∧ i = 2)
    if dx ≤ x ∧ dy ≤ y ∧ s ≤ v.1 ∧ (corr = false ∨ dividesTwo)
    then mobiusSign (dx+dy) * (ratioF p t i j : ℤ) else 0

theorem localExactF_eq {p : ℕ} (hp : p.Prime) (t : Splitting) (x y s : ℕ) (corr : Bool) :
    localExact p t x y s corr = localExactF p t x y s corr := by
  unfold localExact localExactF
  simp only [isum_eq, ratioF_eq hp]

/-- `localWeighted` with the splitting type, valuation and cutoff as parameters. -/
def lwCore (p e δ : ℕ) (t : Splitting) (s : ℕ) (corr : Bool) : ℤ :=
  isum (e+1) fun x => isum (if t = .split then e+1 else 1) fun y =>
    let m := (norms t x y).2
    if δ+m ≤ e then (e-δ-m+1 : ℕ) * localExactF p t x y s corr else 0

def lwF (p e D c : ℕ) (corr : Bool) : ℤ :=
  lwCore p e (vF p D) (splitF p D) (conductorCutoff p D c) corr

theorem lwF_eq {p : ℕ} (hp : p.Prime) (e D c : ℕ) (corr : Bool) :
    localWeighted p e D c corr = lwF p e D c corr := by
  unfold localWeighted lwF lwCore
  simp only [isum_eq, vF_eq hp, splitF_eq, localExactF_eq hp]

end Paper60.FullScanWork.Local69
