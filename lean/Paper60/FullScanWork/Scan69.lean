import Paper60.FullScanWork.Mem69
import Paper60.FullScanWork.DFSSound

/-! # The large-prime DFS of the Proposition 6.9 scan

`chkM C f s n ls T` mirrors `Checker.chkL`: it walks the same tree of multipliers `m > 1` with
prime factors in the table `T` and `G(x·m) ≥ 1`, but additionally carries the level `n = x·m`
and the factorization entries `ls` of its large primes, and runs the member check
`memOK` at every member node.  `chkM_sound`: a successful run returns the exact cardinality of
`MS x q₀` and certifies `Good (x·m)` for all its elements. -/

namespace Paper60.FullScanWork.Scan69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Paper60.FullScanWork.Defs Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic
open Paper60.FullScanWork.FixedPoint Paper60.FullScanWork.NodeSound Paper60.FullScanWork.DFSSound
open Fast69 Fac69 Bound69 Mem69 Cls69

set_option linter.deprecated false

/-- Fixed data of a smooth part `x`: its 2-entry, its odd entries (`3, 5, 7`) and the list of
separately certified levels. -/
structure Ctx where
  two : Option FE
  sodds : List FE
  T : CT
  SL : List Nat

/-- Validity of the context: exact class-number tree and certified levels. -/
def CtxOK (C : Ctx) : Prop := CTOK C.T ∧ ∀ m ∈ C.SL, Good m

/-- A bit bound: `q < 2 ^ bitsQ q`. -/
def bitsQ (q : Nat) : Nat :=
  if q < 1024 then
    if q < 64 then (if q < 16 then 4 else if q < 32 then 5 else 6)
    else if q < 256 then (if q < 128 then 7 else 8) else if q < 512 then 9 else 10
  else if q < 16384 then (if q < 2048 then 11 else if q < 4096 then 12 else if q < 8192 then 13 else 14)
  else if q < 32768 then 15 else if q < 65536 then 16 else q

theorem bitsQ_lt (q : ℕ) : q < 2 ^ bitsQ q := by
  unfold bitsQ
  split_ifs <;> first | (norm_num; omega) | exact Nat.lt_two_pow_self

def tabE (q e : Nat) : List Nat :=
  match e with
  | 1 => [2, 2, 1]
  | 2 => [q + 1, q + 3, 2]
  | _ => lmTab q e

theorem tabE_eq {q e : ℕ} (hq : 3 < q) : tabE q e = lmTab q e := by
  match e with
  | 1 => exact (lmTab_one hq).symm
  | 2 => exact (lmTab_two hq).symm
  | 0 => rfl
  | k+3 => rfl

def mkE (d : PEnt) (e : Nat) : FE := ⟨d.q, e, tabE d.q e, d.sqHi, bitsQ d.q⟩

def mchk (C : Ctx) (n : Nat) (ls : List FE) : Bool := memOK C.T C.SL n C.two (C.sodds ++ ls)

def expM (C : Ctx) (rec : St → Nat → List FE → Option Nat) (s : St) (n : Nat) (ls : List FE)
    (d : PEnt) : Nat → List (Nat × Nat) → Option Nat
  | _, [] => if tailB s d < S then some 0 else none
  | e, k :: ks =>
    if S ≤ gLo (child s d e k) then
      if mchk C (n * d.q ^ e) (ls ++ [mkE d e]) then
        match rec (child s d e k) (n * d.q ^ e) (ls ++ [mkE d e]), expM C rec s n ls d (e+1) ks with
        | some a, some b => some (a + 1 + b)
        | _, _ => none
      else none
    else if gHi (child s d e k) < S then expM C rec s n ls d (e+1) ks else none

def chkM (C : Ctx) : Nat → St → Nat → List FE → List PEnt → Option Nat
  | 0, _, _, _, _ => none
  | _+1, _, _, _, [] => none
  | f+1, s, n, ls, d :: ds =>
    if crude s d < S then some 0 else
    match d.ks with
    | [] => none
    | k :: ks =>
      if S ≤ gLo (child s d 1 k) then
        if mchk C (n * d.q ^ 1) (ls ++ [mkE d 1]) then
          match chkM C f (child s d 1 k) (n * d.q ^ 1) (ls ++ [mkE d 1]) ds,
            expM C (fun c' n' ls' => chkM C f c' n' ls' ds) s n ls d 2 ks, chkM C f s n ls ds with
          | some a, some b, some r => some (a + 1 + b + r)
          | _, _, _ => none
        else none
      else if gHi (child s d 1 k) < S then chkM C f s n ls ds else none

/-! ## Soundness -/

/-- `A` has `r` elements and `Good (x * m)` holds on `A`. -/
def CG (x : ℕ) (A : Set ℕ) (r : ℕ) : Prop := A.encard = r ∧ ∀ m ∈ A, Good (x * m)

theorem CG_empty (x : ℕ) : CG x ∅ 0 := ⟨by simp, by simp⟩

theorem CG_union {x : ℕ} {A B : Set ℕ} {a b : ℕ} (h : Disjoint A B) (ha : CG x A a)
    (hb : CG x B b) : CG x (A ∪ B) (a + b) := by
  refine ⟨?_, ?_⟩
  · rw [Set.encard_union_eq h, ha.1, hb.1]; simp
  · rintro m (hm | hm)
    · exact ha.2 m hm
    · exact hb.2 m hm

theorem CG_lift {x y Q qe a : ℕ} (hqe : 0 < qe) (hG : 1 ≤ G y) (hy : y = x * qe) (hgood : Good y)
    (ha : CG y (MS y Q) a) : CG x ((fun m' => qe * m') '' M0 y Q) (a + 1) := by
  rw [M0_eq_insert hG]
  have hinj : Function.Injective (fun m' : ℕ => qe * m') := fun u v h => by
    simpa [Nat.mul_left_cancel_iff hqe] using h
  have h1 : (1 : ℕ) ∉ MS y Q := fun h => by simp [MS] at h
  refine ⟨?_, ?_⟩
  · rw [hinj.encard_image, Set.encard_insert_of_notMem h1, ha.1]; simp
  · rintro m ⟨m', hm', rfl⟩
    have e : x * (qe * m') = y * m' := by rw [hy]; ring
    rw [e]
    rcases hm' with rfl | hm'
    · simpa using hgood
    · exact ha.2 m' hm'

theorem fac_dvd {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) : ∀ pe ∈ fs, pe.1 ∣ n := by
  intro pe hpe
  rw [h.2.2]
  have h1 : pe.1 ^ pe.2 ∣ (fs.map fun pe => pe.1 ^ pe.2).prod :=
    List.dvd_prod (List.mem_map.mpr ⟨pe, hpe, rfl⟩)
  exact dvd_trans (dvd_pow_self _ (by have := (h.2.1 pe hpe).2; omega)) h1

theorem facOK_snoc {n p e : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hp : p.Prime) (he : 1 ≤ e)
    (hlt : ∀ q ∈ fs.map Prod.fst, q < p) : FacOK (n * p ^ e) (fs ++ [(p, e)]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨?_, ?_, ?_⟩
  · rw [List.map_append, List.pairwise_append]
    refine ⟨h1, by simp, ?_⟩
    intro a ha b hb
    simp only [List.map_cons, List.map_nil, List.mem_singleton] at hb
    rw [hb]; exact hlt a ha
  · intro pe hpe
    rcases List.mem_append.mp hpe with h | h
    · exact h2 pe h
    · simp only [List.mem_singleton] at h; rw [h]; exact ⟨hp, he⟩
  · rw [List.map_append, List.prod_append, h3]; simp

theorem ent_extend {C : Ctx} {x : ℕ} {ls : List FE} {d : PEnt} {e : ℕ}
    (hE : EntOK x C.two (C.sodds ++ ls)) (hd : EntSem d) (he : 1 ≤ e)
    (hx : ∀ p, p.Prime → p ∣ x → p < d.q) :
    EntOK (x * d.q ^ e) C.two (C.sodds ++ (ls ++ [mkE d e])) := by
  have hq := hd.prime
  have h11 := hd.ge11
  have hS : SK = S := rfl
  refine ⟨?_, ?_, hE.two, ?_, ?_⟩
  · have := facOK_snoc hE.fac hq he (by
      intro q hqm
      obtain ⟨pe, hpe, rfl⟩ := List.mem_map.mp hqm
      exact hx pe.1 (hE.fac.2.1 pe hpe).1 (fac_dvd hE.fac pe hpe))
    simpa [List.map_append, mkE] using this
  · intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hf | hf | hf
    · exact hE.tab f (List.mem_append_left _ hf)
    · exact hE.tab f (List.mem_append_right _ (List.mem_append_left _ hf))
    · exact hE.tab f (List.mem_append_right _ (List.mem_append_right _ hf))
    · subst hf; exact tabE_eq (by omega)
  · intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hf | hf
    · exact hE.odd f (by simp [hf])
    · exact hE.odd f (by simp [hf])
    · subst hf; show d.q ≠ 2; omega
  · intro f hf
    simp only [List.mem_append, List.mem_singleton] at hf
    rcases hf with hf | hf | hf
    · exact hE.sq f (by simp [hf])
    · exact hE.sq f (by simp [hf])
    · subst hf
      refine ⟨?_, bitsQ_lt d.q⟩
      show d.q * SK * SK ≤ d.sqHi * d.sqHi
      have h1 := hd.sq
      have hSp : (0:ℝ) < S := by exact_mod_cast S_pos
      have h2 : (d.q : ℝ) ≤ ((d.sqHi : ℝ) / S) ^ 2 := by
        have h0 : (0:ℝ) ≤ Real.sqrt d.q := Real.sqrt_nonneg _
        have := Real.sq_sqrt (Nat.cast_nonneg d.q : (0:ℝ) ≤ d.q)
        nlinarith
      rw [div_pow, le_div_iff₀ (by positivity)] at h2
      rw [hS]
      exact_mod_cast (by nlinarith : (d.q : ℝ) * S * S ≤ d.sqHi * d.sqHi)

section
variable {C : Ctx} (hC : CtxOK C)
include hC

theorem good_of_mchk {x : ℕ} {ls : List FE} (hE : EntOK x C.two (C.sodds ++ ls))
    (h : mchk C x ls = true) : Good x :=
  memOK_sound hC.1 hC.2 hE h

theorem expM_sound {f : ℕ} {ds' : List PEnt} {d' d : PEnt} {x : ℕ} {s : St} {ls : List FE}
    (IH : ∀ (s : St) (r : ℕ) (x : ℕ) (ls : List FE), chkM C f s x ls (d' :: ds') = some r →
      StOK x s → (∀ p, p.Prime → p ∣ x → p < d'.q) → EntOK x C.two (C.sodds ++ ls) →
      CG x (MS x d'.q) r)
    (hc : NodeCtx x s d d') (hE : EntOK x C.two (C.sodds ++ ls)) :
    ∀ (ks : List (ℕ × ℕ)) (e : ℕ) (r : ℕ),
      expM C (fun c' n' ls' => chkM C f c' n' ls' (d' :: ds')) s x ls d e ks = some r →
      d.ks.drop (e - 1) = ks → 1 ≤ e → CG x (U x d.q d'.q e) r := by
  have hq := hc.ent.prime
  have h11 : 11 ≤ d'.q := by have := hc.ent.ge11; have := hc.lt; omega
  intro ks
  induction ks with
  | nil =>
    intro e r h hdrop he
    simp only [expM] at h
    split_ifs at h with htl
    cases h
    have hlen : d.ks.length + 1 ≤ e := by
      have := List.drop_eq_nil_iff.mp hdrop; omega
    have : U x d.q d'.q e = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro m ⟨e', he', hm⟩
      have hG := tail_sound hc.st hc.ent hc.ndvd (show d.ks.length + 1 ≤ e' by omega)
      have hlt : G (x * d.q ^ e') < 1 := by
        have : (tailB s d : ℝ) / S < 1 := by
          rw [div_lt_one S_pos]; exact_mod_cast htl
        linarith
      rw [Layer_empty hc.st.pos hq hc.lt h11 hc.below hlt] at hm
      exact hm
    rw [this]; exact CG_empty x
  | cons k ks ih =>
    intro e r h hdrop he
    obtain ⟨⟨hlt, hk⟩, hdrop'⟩ := drop_cons _ _ _ _ hdrop
    have hkenc : Enc (kappa d.q e) k.1 k.2 := by
      have := hc.ent.ks (e - 1) hlt
      rw [hk, show e - 1 + 1 = e by omega] at this
      exact this
    have hst := child_ok hc.st hc.ent hc.ndvd he hkenc
    have hg := g_bounds hst
    rw [show e - 1 + 1 = e by omega] at hdrop'
    simp only [expM] at h
    rw [U_split]
    split_ifs at h with hlo hm hhi
    · -- member
      cases hrec : chkM C f (child s d e k) (x * d.q ^ e) (ls ++ [mkE d e]) (d' :: ds') with
      | none => rw [hrec] at h; simp at h
      | some a =>
        cases hnext : expM C (fun c' n' ls' => chkM C f c' n' ls' (d' :: ds')) s x ls d (e+1) ks with
        | none => rw [hrec, hnext] at h; simp at h
        | some b =>
          rw [hrec, hnext] at h
          cases h
          have hGe : 1 ≤ G (x * d.q ^ e) := by
            have : (1:ℝ) ≤ (gLo (child s d e k) : ℝ) / S := by
              rw [le_div_iff₀ S_pos, one_mul]; exact_mod_cast hlo
            linarith [hg.1]
          have hE' := ent_extend hE hc.ent he hc.below
          have ha := IH _ a _ _ hrec hst (primes_mul_pow_lt hq hc.lt hc.below) hE'
          have hL : CG x (Layer x d.q d'.q e) (a + 1) :=
            CG_lift (pow_pos hq.pos e) hGe rfl (good_of_mchk hC hE' hm) ha
          exact CG_union (U_disj hq hc.lt) hL (ih (e+1) b hnext hdrop' (by omega))
    · -- dead
      have hGlt : G (x * d.q ^ e) < 1 := by
        have : (gHi (child s d e k) : ℝ) / S < 1 := by
          rw [div_lt_one S_pos]; exact_mod_cast hhi
        linarith [hg.2]
      rw [Layer_empty hc.st.pos hq hc.lt h11 hc.below hGlt, Set.empty_union]
      exact ih (e+1) r h hdrop' (by omega)

theorem chkM_sound : ∀ (f : ℕ) (s : St) (d : PEnt) (ds : List PEnt) (r : ℕ) (x : ℕ) (ls : List FE),
    chkM C f s x ls (d :: ds) = some r → TabOK (d :: ds) → StOK x s →
    (∀ p, p.Prime → p ∣ x → p < d.q) → EntOK x C.two (C.sodds ++ ls) → CG x (MS x d.q) r := by
  intro f
  induction f with
  | zero => intro s d ds r x ls h; simp [chkM] at h
  | succ f IH =>
    intro s d ds r x ls h hT hs hx hE
    have hd : EntSem d := hT.1 d (List.mem_cons_self ..)
    have hq := hd.prime
    unfold chkM at h
    by_cases hcr : crude s d < S
    · rw [if_pos hcr] at h
      cases h
      have : MS x d.q = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro m ⟨hm1, hmp, hg⟩
        have h1 := crude_sound hs hd hx hm1 hmp
        have : (crude s d : ℝ) / S < 1 := by rw [div_lt_one S_pos]; exact_mod_cast hcr
        linarith
      rw [this]; exact CG_empty x
    rw [if_neg hcr] at h
    cases ds with
    | nil =>
      exfalso
      cases hks : d.ks with
      | nil => rw [hks] at h; simp at h
      | cons k ks =>
        rw [hks] at h
        simp only at h
        cases f <;> simp [chkM] at h
    | cons d' ds' =>
    have hTd : TabOK (d' :: ds') :=
      ⟨fun z hz => hT.1 z (List.mem_cons_of_mem _ hz), hT.2.2⟩
    obtain ⟨hlt, hgap⟩ := hT.2.1
    have hc : NodeCtx x s d d' := ⟨hs, hd, hlt, hgap, hx⟩
    have h11 : 11 ≤ d'.q := by have := hd.ge11; omega
    have IH' : ∀ (s : St) (r : ℕ) (x : ℕ) (ls : List FE), chkM C f s x ls (d' :: ds') = some r →
        StOK x s → (∀ p, p.Prime → p ∣ x → p < d'.q) → EntOK x C.two (C.sodds ++ ls) →
        CG x (MS x d'.q) r :=
      fun s r x ls h hs hx hE => IH s d' ds' r x ls h hTd hs hx hE
    have hxQ : ∀ p, p.Prime → p ∣ x → p < d'.q := fun p hp hpd => lt_trans (hx p hp hpd) hlt
    rw [MS_split hq hlt hgap]
    cases hks : d.ks with
    | nil => rw [hks] at h; simp at h
    | cons k ks =>
      rw [hks] at h
      simp only at h
      have hkenc : Enc (kappa d.q 1) k.1 k.2 := by
        have := hd.ks 0 (by rw [hks]; simp)
        simp only [hks, List.getElem_cons_zero, zero_add] at this
        exact this
      have hst := child_ok hs hd hc.ndvd le_rfl hkenc
      have hg := g_bounds hst
      split_ifs at h with hlo hm hhi
      · cases hrec : chkM C f (child s d 1 k) (x * d.q ^ 1) (ls ++ [mkE d 1]) (d' :: ds') with
        | none => rw [hrec] at h; simp at h
        | some a =>
        cases hexp : expM C (fun c' n' ls' => chkM C f c' n' ls' (d' :: ds')) s x ls d 2 ks with
        | none => rw [hrec, hexp] at h; simp at h
        | some b =>
        cases hrest : chkM C f s x ls (d' :: ds') with
        | none => rw [hrec, hexp, hrest] at h; simp at h
        | some r' =>
        rw [hrec, hexp, hrest] at h
        cases h
        have hGe : 1 ≤ G (x * d.q ^ 1) := by
          have : (1:ℝ) ≤ (gLo (child s d 1 k) : ℝ) / S := by
            rw [le_div_iff₀ S_pos, one_mul]; exact_mod_cast hlo
          linarith [hg.1]
        have hE' := ent_extend hE hd le_rfl hx
        have ha := IH' _ a _ _ hrec hst (primes_mul_pow_lt hq hlt hx) hE'
        have hL : CG x (Layer x d.q d'.q 1) (a + 1) :=
          CG_lift (pow_pos hq.pos 1) hGe rfl (good_of_mchk hC hE' hm) ha
        have hU2 := expM_sound hC IH' hc hE ks 2 b hexp (by rw [hks]; simp) (by norm_num)
        have hR := IH' s r' x ls hrest hs hxQ hE
        have hU1 : CG x (U x d.q d'.q 1) (a + 1 + b) := by
          rw [U_split]; exact CG_union (U_disj hq hlt) hL hU2
        rw [Set.union_comm]
        exact CG_union (MS_disj hq hlt).symm hU1 hR
      · -- the branch at `q` is dead
        have hGlt : G (x * d.q ^ 1) < 1 := by
          have : (gHi (child s d 1 k) : ℝ) / S < 1 := by
            rw [div_lt_one S_pos]; exact_mod_cast hhi
          linarith [hg.2]
        have hU : U x d.q d'.q 1 = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro m ⟨e, he, m', ⟨hm0, hmp, hgm⟩, rfl⟩
          have hco := coprime_of_sep (primes_mul_pow_lt (e := e) hq hlt hx) hmp
          have h1 := G_ext_le m' hm0 (fun p hp hpd => le_trans h11 (hmp p hp hpd)) (x * d.q ^ e)
            (Nat.mul_pos hs.pos (pow_pos hq.pos e)) hco
          have h2 := G_pow_le hs.pos hq hd.ge11 hc.ndvd he
          linarith
        rw [hU, Set.union_empty]
        exact IH' s r x ls h hs hxQ hE

end

end Paper60.FullScanWork.Scan69
