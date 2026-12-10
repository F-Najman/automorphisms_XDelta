import Paper60.FullScanWork.Scan69
import Paper60.FullScanWork.Full68

/-! # The smooth level of the Proposition 6.9 scan

A smooth part `x = 2^a 3^b 5^c 7^d` is given by its exponent list `[a, b, c, d]`.  `xchk SL es`
recomputes the DFS state of `x` from the verified small-prime entries `Data.small`, builds the
factorization entries of `x`, checks `x` itself if it is a candidate, and runs the large-prime
DFS `chkM` on the verified table `Data.table`.  `xchk_sound`: a successful run returns the
cardinality of `Aset x = {x m ∈ candidates : all primes of m are ≥ 11}` and certifies `Good` on
it. -/

namespace Paper60.FullScanWork.X69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Paper60.FullScanWork.Defs Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic
open Paper60.FullScanWork.FixedPoint Paper60.FullScanWork.NodeSound Paper60.FullScanWork.DFSSound
open Paper60.FullScanWork.CheckerS Paper60.FullScanWork.SmallEnt
open Fast69 Fac69 Bound69 Mem69 Cls69 Scan69

set_option linter.deprecated false

def SQ8 : Nat := 962463876672018046180135089910500227709
def SQ3 : Nat := 589386348426860482768174911371534154634
def SQ5 : Nat := 760894503979744209794847347199792877673
def SQ7 : Nat := 900302518413235012075259862738701787350

theorem sq8_ok : 8 * SK * SK ≤ SQ8 * SQ8 := by decide +kernel
theorem sq3_ok : 3 * SK * SK ≤ SQ3 * SQ3 := by decide +kernel
theorem sq5_ok : 5 * SK * SK ≤ SQ5 * SQ5 := by decide +kernel
theorem sq7_ok : 7 * SK * SK ≤ SQ7 * SQ7 := by decide +kernel

def fe2 (a : Nat) : Option FE := if a = 0 then none else some ⟨2, a, lmTab 2 a, SQ8, 2⟩
def feO (p e sq : Nat) : List FE := if e = 0 then [] else [⟨p, e, lmTab p e, sq, bitsQ p⟩]
def soddsOf (b c d : Nat) : List FE := feO 3 b SQ3 ++ feO 5 c SQ5 ++ feO 7 d SQ7

def recAt (d : SEnt) (e : Nat) : SRec := d.recs.getD (e - 1) default

def stStep (s : St) (d : SEnt) (e : Nat) : St :=
  if e = 0 then s else child s (toPEnt d) e ((recAt d e).kLo, (recAt d e).kHi)

def stOf : List SEnt → List Nat → St → St
  | d :: R, e :: es, s => stOf R es (stStep s d e)
  | _, _, s => s

def xOf (a b c d : Nat) : Nat := 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d

def ctxOf (T : CT) (SL : List Nat) (a b c d : Nat) : Ctx := ⟨fe2 a, soddsOf b c d, T, SL⟩

/-- The smooth part itself: `1` if it is a candidate (then checked), `0` if not. -/
def memPart (C : Ctx) (s : St) (x : Nat) : Option Nat :=
  if S ≤ gLo s then (if 2 ≤ x then (if mchk C x [] then some 1 else none) else some 0)
  else if gHi s < S then some 0 else none

def xchk (T : CT) (SL : List Nat) (es : List Nat) : Option Nat :=
  match es with
  | [a, b, c, d] =>
    if a ≤ 59 ∧ b ≤ 59 ∧ c ≤ 59 ∧ d ≤ 59 then
      match memPart (ctxOf T SL a b c d) (stOf Data.small [a, b, c, d] rootSt) (xOf a b c d),
        chkM (ctxOf T SL a b c d) 100000 (stOf Data.small [a, b, c, d] rootSt) (xOf a b c d) []
          Data.table with
      | some u, some v => some (u + v)
      | _, _ => none
    else none
  | _ => none

def xOfE (es : List Nat) : Nat :=
  match es with
  | [a, b, c, d] => xOf a b c d
  | _ => 0

def runL (T : CT) (SL : List Nat) : List (List Nat) → Option Nat
  | [] => some 0
  | es :: L =>
    match xchk T SL es, runL T SL L with
    | some a, some b => some (a + b)
    | _, _ => none

/-! ## Soundness -/

theorem small_facts : (∀ d ∈ Data.small, SEntSem d) ∧ Data.small.map SEnt.p = [2, 3, 5, 7] := by
  obtain ⟨hR, hmap⟩ := smallOK_sound Full68.small_ok Data.small_kap
  exact ⟨hR, hmap⟩

theorem small_len : Data.small.all (fun d => d.recs.length == 59) = true := by decide +kernel

theorem recsSem_get : ∀ (d : SEnt) (k : ℕ) (rs : List SRec), RecsSem d k rs →
    ∀ i (h : i < rs.length), RecSem d (k + i) rs[i]
  | _, _, [], _, i, h => by simp at h
  | d, k, r :: rs, hR, 0, _ => by simpa using hR.1
  | d, k, r :: rs, hR, i+1, h => by
    have := recsSem_get d (k+1) rs hR.2 i (by simp at h; omega)
    simpa [show k + 1 + i = k + (i + 1) by omega] using this

theorem prime_dvd_pow_prime {p q e : ℕ} (hp : p.Prime) (hq : q.Prime) (h : p ∣ q ^ e) : p = q :=
  (Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)

theorem stStep_ok {x : ℕ} {s : St} {d : SEnt} {e : ℕ} (hs : StOK x s) (hd : SEntSem d)
    (hlen : d.recs.length = 59) (he : e ≤ 59) (hx : ∀ p, p.Prime → p ∣ x → p < d.p) :
    StOK (x * d.p ^ e) (stStep s d e) := by
  unfold stStep
  split_ifs with h0
  · subst h0; simpa using hs
  · have hlt : e - 1 < d.recs.length := by omega
    have hR := recsSem_get d 1 d.recs hd.recs (e - 1) hlt
    rw [show 1 + (e - 1) = e by omega] at hR
    have hrec : recAt d e = d.recs[e - 1] := by
      unfold recAt; rw [List.getD_eq_getElem _ _ hlt]
    have hk : Enc (kappa (toPEnt d).q e) ((recAt d e).kLo, (recAt d e).kHi).1
        ((recAt d e).kLo, (recAt d e).kHi).2 := by
      rw [hrec]; exact hR.k
    have hqx : ¬ (toPEnt d).q ∣ x := fun h => by have := hx d.p hd.prime h; omega
    exact child_ok_gen (d := toPEnt d) (k := ((recAt d e).kLo, (recAt d e).kHi)) hs hd.prime hd.lg
      hqx (by omega) hk

theorem small_split : ∃ d2 d3 d5 d7 : SEnt, Data.small = [d2, d3, d5, d7] ∧ d2.p = 2 ∧
    d3.p = 3 ∧ d5.p = 5 ∧ d7.p = 7 := by
  have h := small_facts.2
  generalize Data.small = R at h ⊢
  rcases R with _ | ⟨d2, _ | ⟨d3, _ | ⟨d5, _ | ⟨d7, _ | ⟨d8, rest⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨d2, d3, d5, d7, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2⟩

theorem primes_x {a b c d p : ℕ} (hp : p.Prime) (h : p ∣ xOf a b c d) :
    p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  unfold xOf at h
  rcases (Nat.Prime.dvd_mul hp).mp h with h | h
  · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · exact Or.inl (prime_dvd_pow_prime hp Nat.prime_two h)
      · exact Or.inr (Or.inl (prime_dvd_pow_prime hp Nat.prime_three h))
    · exact Or.inr (Or.inr (Or.inl (prime_dvd_pow_prime hp Nat.prime_five h)))
  · exact Or.inr (Or.inr (Or.inr (prime_dvd_pow_prime hp (by norm_num) h)))

theorem stOf_ok {a b c d : ℕ} (ha : a ≤ 59) (hb : b ≤ 59) (hc : c ≤ 59) (hd : d ≤ 59) :
    StOK (xOf a b c d) (stOf Data.small [a, b, c, d] rootSt) := by
  obtain ⟨d2, d3, d5, d7, hsm, h2, h3, h5, h7⟩ := small_split
  have hsem := small_facts.1
  have hlen := small_len
  rw [hsm] at hsem hlen ⊢
  simp only [List.all_cons, List.all_nil, Bool.and_true, Bool.and_eq_true, beq_iff_eq] at hlen
  have s2 := hsem d2 (by simp)
  have s3 := hsem d3 (by simp)
  have s5 := hsem d5 (by simp)
  have s7 := hsem d7 (by simp)
  show StOK _ (stStep (stStep (stStep (stStep rootSt d2 a) d3 b) d5 c) d7 d)
  have e : xOf a b c d = 1 * d2.p ^ a * d3.p ^ b * d5.p ^ c * d7.p ^ d := by
    rw [h2, h3, h5, h7, xOf]; ring
  rw [e]
  apply stStep_ok _ s7 hlen.2.2.2 hd
  · intro p hp hpd
    have : p ∣ xOf a b c 0 := by rw [xOf]; rw [h2, h3, h5] at hpd; simpa using hpd
    rcases primes_x hp this with h | h | h | h <;> subst h <;> try omega
    exfalso; unfold xOf at this; simp at this
    rcases (Nat.Prime.dvd_mul hp).mp this with h | h
    · rcases (Nat.Prime.dvd_mul hp).mp h with h | h
      · have := prime_dvd_pow_prime hp Nat.prime_two h; omega
      · have := prime_dvd_pow_prime hp Nat.prime_three h; omega
    · have := prime_dvd_pow_prime hp Nat.prime_five h; omega
  apply stStep_ok _ s5 hlen.2.2.1 hc
  · intro p hp hpd
    rw [h2, h3, one_mul] at hpd
    rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
    · have := prime_dvd_pow_prime hp Nat.prime_two h; omega
    · have := prime_dvd_pow_prime hp Nat.prime_three h; omega
  apply stStep_ok _ s3 hlen.2.1 hb
  · intro p hp hpd
    rw [h2, one_mul] at hpd
    have := prime_dvd_pow_prime hp Nat.prime_two hpd; omega
  apply stStep_ok root_ok s2 hlen.1 ha
  · intro p hp hpd
    exact absurd (Nat.le_of_dvd one_pos hpd) (by have := hp.two_le; omega)

/-! ### Entries of the smooth part -/

def ifl (p e : ℕ) : List (ℕ × ℕ) := if e = 0 then [] else [(p, e)]

theorem facOK_snocIf {n p e : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hp : p.Prime)
    (hlt : ∀ q ∈ fs.map Prod.fst, q < p) : FacOK (n * p ^ e) (fs ++ ifl p e) := by
  unfold ifl
  split_ifs with h0
  · subst h0; simpa using h
  · exact facOK_snoc h hp (by omega) hlt

theorem map_entries (a b c d : ℕ) :
    ((fe2 a).toList ++ soddsOf b c d).map (fun f => (f.p, f.e)) =
      ((([] ++ ifl 2 a) ++ ifl 3 b) ++ ifl 5 c) ++ ifl 7 d := by
  unfold fe2 soddsOf feO ifl
  split_ifs <;> simp

theorem mem_ifl {p e q : ℕ} (h : q ∈ (ifl p e).map Prod.fst) : q = p := by
  unfold ifl at h; split_ifs at h <;> simp at h; exact h

theorem fac_x (a b c d : ℕ) :
    FacOK (xOf a b c d) (((fe2 a).toList ++ soddsOf b c d).map (fun f => (f.p, f.e))) := by
  rw [map_entries]
  have e : xOf a b c d = 1 * 2 ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by unfold xOf; ring
  rw [e]
  refine facOK_snocIf (facOK_snocIf (facOK_snocIf (facOK_snocIf facOK_nil Nat.prime_two
    (by simp)) Nat.prime_three ?_) Nat.prime_five ?_) (by norm_num) ?_
  · intro q hq; simp only [List.map_append, List.nil_append] at hq
    have := mem_ifl hq; omega
  · intro q hq; simp only [List.map_append, List.nil_append, List.mem_append] at hq
    rcases hq with hq | hq <;> have := mem_ifl hq <;> omega
  · intro q hq; simp only [List.map_append, List.nil_append, List.mem_append] at hq
    rcases hq with (hq | hq) | hq <;> have := mem_ifl hq <;> omega

theorem mem_feO {p e sq : ℕ} {f : FE} (h : f ∈ feO p e sq) :
    f = ⟨p, e, lmTab p e, sq, bitsQ p⟩ := by
  unfold feO at h; split_ifs at h <;> simp at h; exact h

theorem mem_sodds {b c d : ℕ} {f : FE} (h : f ∈ soddsOf b c d) :
    f = ⟨3, b, lmTab 3 b, SQ3, bitsQ 3⟩ ∨ f = ⟨5, c, lmTab 5 c, SQ5, bitsQ 5⟩ ∨
      f = ⟨7, d, lmTab 7 d, SQ7, bitsQ 7⟩ := by
  unfold soddsOf at h
  simp only [List.mem_append] at h
  rcases h with (h | h) | h
  · exact Or.inl (mem_feO h)
  · exact Or.inr (Or.inl (mem_feO h))
  · exact Or.inr (Or.inr (mem_feO h))

theorem ent_x (a b c d : ℕ) : EntOK (xOf a b c d) (fe2 a) (soddsOf b c d ++ []) := by
  rw [List.append_nil]
  refine ⟨fac_x a b c d, ?_, ?_, ?_, ?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · unfold fe2 at hf; split_ifs at hf <;> simp at hf; subst hf; rfl
    · rcases mem_sodds hf with rfl | rfl | rfl <;> rfl
  · intro f hf
    unfold fe2 at hf; split_ifs at hf; simp at hf; subst hf
    exact ⟨by first | rfl | trivial, sq8_ok⟩
  · intro f hf
    rcases mem_sodds hf with rfl | rfl | rfl <;> simp
  · intro f hf
    rcases mem_sodds hf with rfl | rfl | rfl
    · exact ⟨sq3_ok, bitsQ_lt 3⟩
    · exact ⟨sq5_ok, bitsQ_lt 5⟩
    · exact ⟨sq7_ok, bitsQ_lt 7⟩

/-! ### The sets of a smooth part -/

/-- The candidates with smooth part `x`. -/
def Aset (x : ℕ) : Set ℕ :=
  (fun m => x * m) '' {m | 0 < m ∧ (∀ p, p.Prime → p ∣ m → 11 ≤ p) ∧ 1 ≤ G (x * m) ∧ 2 ≤ x * m}

theorem Aset_sub (x : ℕ) : Aset x ⊆ candidates := by
  rintro n ⟨m, ⟨-, -, hG, h2⟩, rfl⟩
  exact ⟨h2, hG⟩

theorem Aset_split {x : ℕ} (hx : 0 < x) :
    Aset x = {n | n = x ∧ 1 ≤ G x ∧ 2 ≤ x} ∪ (fun m => x * m) '' MS x 11 := by
  ext n
  simp only [Aset, MS, Set.mem_image, Set.mem_setOf_eq, Set.mem_union]
  constructor
  · rintro ⟨m, ⟨hm0, hmp, hG, h2⟩, rfl⟩
    rcases Nat.lt_or_ge 1 m with h | h
    · right; exact ⟨m, ⟨h, hmp, hG⟩, rfl⟩
    · left
      have : m = 1 := by omega
      subst this
      simp only [mul_one] at hG h2 ⊢
      exact ⟨trivial, hG, h2⟩
  · rintro (⟨rfl, hG, h2⟩ | ⟨m, ⟨h1, hmp, hG⟩, rfl⟩)
    · refine ⟨1, ⟨one_pos, ?_, by simpa using hG, by simpa using h2⟩, by simp⟩
      intro p hp hpd; exact absurd (Nat.le_of_dvd one_pos hpd) (by have := hp.two_le; omega)
    · refine ⟨m, ⟨by omega, hmp, hG, ?_⟩, rfl⟩
      nlinarith

theorem memPart_sound {C : Ctx} (hC : CtxOK C) {s : St} {x u : ℕ} (hs : StOK x s)
    (hE : EntOK x C.two (C.sodds ++ [])) (h : memPart C s x = some u) :
    (u = 1 ∧ 1 ≤ G x ∧ 2 ≤ x ∧ Good x) ∨ (u = 0 ∧ ¬ (1 ≤ G x ∧ 2 ≤ x)) := by
  have hg := g_bounds hs
  unfold memPart at h
  split_ifs at h with hlo h2 hm hhi
  · cases h
    left
    refine ⟨rfl, ?_, h2, good_of_mchk hC hE hm⟩
    have : (1:ℝ) ≤ (gLo s : ℝ) / S := by rw [le_div_iff₀ S_pos, one_mul]; exact_mod_cast hlo
    linarith [hg.1]
  · cases h
    exact Or.inr ⟨rfl, fun h => h2 h.2⟩
  · cases h
    right
    refine ⟨rfl, fun h => ?_⟩
    have : (gHi s : ℝ) / S < 1 := by rw [div_lt_one S_pos]; exact_mod_cast hhi
    linarith [hg.2, h.1]

theorem xchk_sound {T : CT} {SL : List ℕ} (hC : CTOK T ∧ ∀ m ∈ SL, Good m) {a b c d r : ℕ}
    (h : xchk T SL [a, b, c, d] = some r) :
    (Aset (xOf a b c d)).encard = r ∧ ∀ n ∈ Aset (xOf a b c d), Good n := by
  dsimp only [xchk] at h
  split_ifs at h with hg
  obtain ⟨ha, hb, hc, hd⟩ := hg
  have hC' : CtxOK (ctxOf T SL a b c d) := hC
  have hs := stOf_ok ha hb hc hd
  have hE : EntOK (xOf a b c d) (ctxOf T SL a b c d).two ((ctxOf T SL a b c d).sodds ++ []) :=
    ent_x a b c d
  have hx0 : 0 < xOf a b c d := hs.pos
  cases hm : memPart (ctxOf T SL a b c d) (stOf Data.small [a, b, c, d] rootSt) (xOf a b c d) with
  | none => rw [hm] at h; simp at h
  | some u =>
  cases hk : chkM (ctxOf T SL a b c d) 100000 (stOf Data.small [a, b, c, d] rootSt) (xOf a b c d) []
      Data.table with
  | none => rw [hm, hk] at h; simp at h
  | some v =>
  rw [hm, hk] at h
  simp only [Option.some.injEq] at h
  subst h
  have hmp := memPart_sound hC' hs hE hm
  -- the large-prime part
  have hh := Coprime210.head
  have hCG : CG (xOf a b c d) (MS (xOf a b c d) 11) v := by
    cases hT : Data.table with
    | nil => rw [hT] at hh; simp at hh
    | cons d0 ds0 =>
      rw [hT] at hh hk
      simp only [List.head?_cons, Option.map_some, Option.some.injEq] at hh
      rw [← hh]
      refine chkM_sound hC' 100000 _ d0 ds0 v _ [] hk (hT ▸ Data.table_ok) hs ?_ hE
      intro p hp hpd
      rw [hh]
      rcases primes_x hp hpd with rfl | rfl | rfl | rfl <;> omega
  have hinj : Function.Injective (fun m : ℕ => xOf a b c d * m) := fun u v h => by
    simpa [Nat.mul_left_cancel_iff hx0] using h
  have hdisj : Disjoint {n | n = xOf a b c d ∧ 1 ≤ G (xOf a b c d) ∧ 2 ≤ xOf a b c d}
      ((fun m => xOf a b c d * m) '' MS (xOf a b c d) 11) := by
    rw [Set.disjoint_left]
    rintro n ⟨rfl, -, -⟩ ⟨m, ⟨hm1, -, -⟩, hmx⟩
    have : xOf a b c d * m = xOf a b c d * 1 := by simpa using hmx
    have := hinj this
    omega
  rw [Aset_split hx0]
  refine ⟨?_, ?_⟩
  · rw [Set.encard_union_eq hdisj, hinj.encard_image, hCG.1]
    rcases hmp with ⟨rfl, hG, h2, -⟩ | ⟨rfl, hn⟩
    · have : {n | n = xOf a b c d ∧ 1 ≤ G (xOf a b c d) ∧ 2 ≤ xOf a b c d} = {xOf a b c d} := by
        ext n; simp [hG, h2]
      rw [this, Set.encard_singleton]; push_cast; ring
    · have : {n | n = xOf a b c d ∧ 1 ≤ G (xOf a b c d) ∧ 2 ≤ xOf a b c d} = ∅ := by
        ext n; simp only [Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨-, h⟩; exact hn h
      rw [this, Set.encard_empty]; simp
  · rintro n (⟨rfl, hG, h2⟩ | ⟨m, hm', rfl⟩)
    · rcases hmp with ⟨-, -, -, hgood⟩ | ⟨-, hn⟩
      · exact hgood
      · exact absurd ⟨hG, h2⟩ hn
    · exact hCG.2 m hm'

/-! ### Lists of smooth parts -/

def AsetE (es : List ℕ) : Set ℕ :=
  match es with
  | [a, b, c, d] => Aset (xOf a b c d)
  | _ => ∅

def UL : List (List ℕ) → Set ℕ
  | [] => ∅
  | es :: L => AsetE es ∪ UL L

theorem xchk_shape {T : CT} {SL : List ℕ} {es : List ℕ} {r : ℕ} (h : xchk T SL es = some r) :
    ∃ a b c d, es = [a, b, c, d] := by
  rcases es with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;> simp [xchk] at h
  exact ⟨a, b, c, d, rfl⟩

theorem smooth_unique {a b c d a' b' c' d' n : ℕ} (h : n ∈ Aset (xOf a b c d))
    (h' : n ∈ Aset (xOf a' b' c' d')) : xOf a b c d = xOf a' b' c' d' := by
  obtain ⟨m, ⟨-, hmp, -, -⟩, rfl⟩ := h
  obtain ⟨m', ⟨-, hmp', -, -⟩, he⟩ := h'
  have hs : ∀ a b c d, ∀ p, p.Prime → p ∣ xOf a b c d → p < 11 := fun a b c d p hp hpd => by
    rcases primes_x hp hpd with rfl | rfl | rfl | rfl <;> omega
  have c1 : Nat.Coprime (xOf a b c d) m' := coprime_of_sep (hs a b c d) hmp'
  have c2 : Nat.Coprime (xOf a' b' c' d') m := coprime_of_sep (hs a' b' c' d') hmp
  apply Nat.dvd_antisymm
  · have : xOf a b c d ∣ xOf a' b' c' d' * m' := ⟨m, he⟩
    exact c1.dvd_of_dvd_mul_right this
  · have : xOf a' b' c' d' ∣ xOf a b c d * m := ⟨m', he.symm⟩
    exact c2.dvd_of_dvd_mul_right this

theorem runL_sound {T : CT} {SL : List ℕ} (hC : CTOK T ∧ ∀ m ∈ SL, Good m) :
    ∀ (L : List (List ℕ)) (r : ℕ), runL T SL L = some r → (L.map xOfE).Pairwise (· ≠ ·) →
      (UL L).encard = r ∧ ∀ n ∈ UL L, Good n
  | [], r, h, _ => by
    simp only [runL, Option.some.injEq] at h; subst h; exact ⟨by simp [UL], by simp [UL]⟩
  | es :: L, r, h, hd => by
    unfold runL at h
    cases hx : xchk T SL es with
    | none => rw [hx] at h; simp at h
    | some u =>
    cases hl : runL T SL L with
    | none => rw [hx, hl] at h; simp at h
    | some v =>
    rw [hx, hl] at h
    simp only [Option.some.injEq] at h
    subst h
    obtain ⟨a, b, c, d, rfl⟩ := xchk_shape hx
    have h1 := xchk_sound hC hx
    simp only [List.map_cons, List.pairwise_cons] at hd
    have h2 := runL_sound hC L v hl hd.2
    have hdisj : Disjoint (AsetE [a, b, c, d]) (UL L) := by
      rw [Set.disjoint_left]
      intro n hn hn'
      clear hx hl h2
      induction L with
      | nil => simp [UL] at hn'
      | cons es' L ih =>
        simp only [UL, Set.mem_union] at hn'
        simp only [List.map_cons, List.mem_cons, forall_eq_or_imp] at hd
        rcases hn' with hn' | hn'
        · rcases es' with _ | ⟨a', _ | ⟨b', _ | ⟨c', _ | ⟨d', _ | ⟨e', rest⟩⟩⟩⟩⟩ <;>
            simp [AsetE] at hn'
          exact hd.1.1 (smooth_unique hn hn')
        · exact ih ⟨hd.1.2, (List.pairwise_cons.mp hd.2).2⟩ hn'
    refine ⟨?_, ?_⟩
    · show (AsetE [a, b, c, d] ∪ UL L).encard = _
      rw [Set.encard_union_eq hdisj, h2.1]
      have : AsetE [a, b, c, d] = Aset (xOf a b c d) := rfl
      rw [this, h1.1]; push_cast; ring
    · intro n hn
      rcases hn with hn | hn
      · exact h1.2 n hn
      · exact h2.2 n hn

theorem UL_sub : ∀ L : List (List ℕ), UL L ⊆ candidates
  | [] => by simp [UL]
  | es :: L => by
    apply Set.union_subset _ (UL_sub L)
    rcases es with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, rest⟩⟩⟩⟩⟩ <;>
      simp only [AsetE, Set.empty_subset]
    exact Aset_sub _

theorem cand_encard : candidates.encard = 2370285 := by
  have h := Full68.summ
  rw [← Full68.cand_eq] at h
  exact h.1

/-- The complete scan from a successful run over a list of distinct smooth parts. -/
theorem good_all {T : CT} {SL : List ℕ} (hC : CTOK T ∧ ∀ m ∈ SL, Good m) (L : List (List ℕ))
    (hrun : runL T SL L = some 2370285) (hd : (L.map xOfE).Pairwise (· ≠ ·)) :
    ∀ n ∈ candidates, Good n := by
  obtain ⟨h1, h2⟩ := runL_sound hC L _ hrun hd
  have hfin : (UL L).Finite := Set.finite_of_encard_eq_coe h1
  have heq : UL L = candidates :=
    hfin.eq_of_subset_of_encard_le (UL_sub L) (by rw [h1, cand_encard]; rfl)
  intro n hn
  rw [← heq] at hn
  exact h2 n hn

end Paper60.FullScanWork.X69
