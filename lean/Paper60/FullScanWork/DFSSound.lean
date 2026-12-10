import Paper60.FullScanWork.NodeSound

/-! # Soundness of the large-prime DFS `chkL`

For a node `x` and a bound `Q`, `MS x Q` is the set of multipliers `m > 1` whose prime
factors are all `≥ Q` and with `G(x m) ≥ 1`.  `chkL_sound` shows that a successful run of
`chkL` returns the exact cardinality and the maximum of `MS x q₀`, `q₀` the first table prime. -/

namespace Paper60.FullScanWork.DFSSound

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic
open Paper60.FullScanWork.FixedPoint Paper60.FullScanWork.NodeSound

def MS (x Q : ℕ) : Set ℕ := {m | 1 < m ∧ (∀ p, p.Prime → p ∣ m → Q ≤ p) ∧ 1 ≤ G (x * m)}
def M0 (y Q : ℕ) : Set ℕ := {m | 0 < m ∧ (∀ p, p.Prime → p ∣ m → Q ≤ p) ∧ 1 ≤ G (y * m)}
def Layer (x q Q e : ℕ) : Set ℕ := (fun m' => q ^ e * m') '' M0 (x * q ^ e) Q
def U (x q Q e : ℕ) : Set ℕ := {m | ∃ e', e ≤ e' ∧ m ∈ Layer x q Q e'}

/-- `A` has `r.1` elements and maximum `r.2` (`0` if `A` is empty). -/
def Summ (A : Set ℕ) (r : ℕ × ℕ) : Prop :=
  A.encard = r.1 ∧ (∀ m ∈ A, m ≤ r.2) ∧ (r.2 ∈ A ∨ (A = ∅ ∧ r.2 = 0))

theorem Summ_empty : Summ ∅ (0, 0) := ⟨by simp, by simp, Or.inr ⟨rfl, rfl⟩⟩

theorem Summ_union {A B : Set ℕ} {a b : ℕ × ℕ} (h : Disjoint A B) (ha : Summ A a)
    (hb : Summ B b) : Summ (A ∪ B) (comb a b) := by
  obtain ⟨ha1, ha2, ha3⟩ := ha
  obtain ⟨hb1, hb2, hb3⟩ := hb
  refine ⟨?_, ?_, ?_⟩
  · rw [Set.encard_union_eq h, ha1, hb1]; simp [comb]
  · intro m hm
    rcases hm with hm | hm
    · exact le_trans (ha2 m hm) (le_max_left _ _)
    · exact le_trans (hb2 m hm) (le_max_right _ _)
  · simp only [comb]
    rcases ha3 with ha3 | ⟨rfl, ha0⟩ <;> rcases hb3 with hb3 | ⟨rfl, hb0⟩
    · rcases le_total a.2 b.2 with hle | hle
      · left; rw [max_eq_right hle]; exact Or.inr hb3
      · left; rw [max_eq_left hle]; exact Or.inl ha3
    · left; rw [hb0, max_eq_left (Nat.zero_le _)]; exact Or.inl ha3
    · left; rw [ha0, max_eq_right (Nat.zero_le _)]; exact Or.inr hb3
    · right; rw [ha0, hb0]; simp

theorem M0_eq_insert {y Q : ℕ} (hG : 1 ≤ G y) : M0 y Q = insert 1 (MS y Q) := by
  ext m
  simp only [M0, MS, Set.mem_insert_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, hp, hg⟩
    rcases Nat.lt_or_ge 1 m with h | h
    · exact Or.inr ⟨h, hp, hg⟩
    · left; omega
  · rintro (rfl | ⟨h1, hp, hg⟩)
    · refine ⟨one_pos, ?_, by simpa using hG⟩
      intro p hp hpd; exact absurd (Nat.le_of_dvd one_pos hpd) (by have := hp.two_le; omega)
    · exact ⟨by omega, hp, hg⟩

theorem Summ_lift {y Q qe : ℕ} {a : ℕ × ℕ} (hqe : 0 < qe) (hG : 1 ≤ G y) (ha : Summ (MS y Q) a) :
    Summ ((fun m' => qe * m') '' M0 y Q) (lift qe a) := by
  rw [M0_eq_insert hG]
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have hinj : Function.Injective (fun m' : ℕ => qe * m') := fun u v h => by
    simpa [Nat.mul_left_cancel_iff hqe] using h
  have h1 : (1 : ℕ) ∉ MS y Q := fun h => by simp [MS] at h
  refine ⟨?_, ?_, ?_⟩
  · rw [hinj.encard_image, Set.encard_insert_of_notMem h1, ha1]; simp [lift]
  · rintro m ⟨m', hm', rfl⟩
    simp only [lift]
    apply Nat.mul_le_mul_left
    rcases hm' with rfl | hm'
    · exact le_max_left _ _
    · exact le_trans (ha2 m' hm') (le_max_right _ _)
  · left
    simp only [lift]
    refine ⟨max 1 a.2, ?_, rfl⟩
    rcases ha3 with ha3 | ⟨_, ha0⟩
    · have : 1 < a.2 := ha3.1
      rw [max_eq_right this.le]; exact Or.inr ha3
    · rw [ha0]; exact Or.inl rfl

/-! ### Set decompositions -/

theorem not_dvd_of_primes {q Q m : ℕ} (hq : q.Prime) (hqQ : q < Q)
    (hm : ∀ p, p.Prime → p ∣ m → Q ≤ p) : ¬ q ∣ m := fun h => by have := hm q hq h; omega

theorem U_split (x q Q e : ℕ) : U x q Q e = Layer x q Q e ∪ U x q Q (e+1) := by
  ext m
  simp only [U, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e', he', hm⟩
    rcases Nat.eq_or_lt_of_le he' with rfl | h
    · exact Or.inl hm
    · exact Or.inr ⟨e', h, hm⟩
  · rintro (hm | ⟨e', he', hm⟩)
    · exact ⟨e, le_rfl, hm⟩
    · exact ⟨e', by omega, hm⟩

theorem Layer_dvd {x q Q e m : ℕ} (h : m ∈ Layer x q Q e) : q ^ e ∣ m := by
  obtain ⟨m', _, rfl⟩ := h; exact dvd_mul_right _ _

theorem U_disj {x q Q e : ℕ} (hq : q.Prime) (hqQ : q < Q) :
    Disjoint (Layer x q Q e) (U x q Q (e+1)) := by
  rw [Set.disjoint_left]
  rintro m ⟨m', hm', rfl⟩ ⟨e', he', hm2⟩
  have h1 : q ^ (e+1) ∣ q ^ e * m' :=
    dvd_trans (pow_dvd_pow q he') (Layer_dvd hm2)
  rw [pow_succ] at h1
  have h2 : q ∣ m' := Nat.dvd_of_mul_dvd_mul_left (pow_pos hq.pos e) h1
  exact not_dvd_of_primes hq hqQ hm'.2.1 h2

theorem MS_split {x q Q : ℕ} (hq : q.Prime) (hqQ : q < Q) (hgap : Gap q Q) :
    MS x q = MS x Q ∪ U x q Q 1 := by
  ext m
  simp only [MS, U, Layer, M0, Set.mem_union, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hm1, hmp, hg⟩
    by_cases hqm : q ∣ m
    · right
      have hm0 : m ≠ 0 := by omega
      set e := m.factorization q
      have he : 1 ≤ e := hq.factorization_pos_of_dvd hm0 hqm
      have hdec : q ^ e * (m / q ^ e) = m := Nat.ordProj_mul_ordCompl_eq_self m q
      have hnd : ¬ q ∣ m / q ^ e := Nat.not_dvd_ordCompl hq hm0
      refine ⟨e, he, m / q ^ e, ⟨?_, ?_, ?_⟩, hdec⟩
      · rcases Nat.eq_zero_or_pos (m / q ^ e) with h | h
        · rw [h, mul_zero] at hdec; omega
        · exact h
      · intro p hp hpd
        have h1 : q ≤ p := hmp p hp (dvd_trans hpd (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m q)))
        rcases Nat.eq_or_lt_of_le h1 with rfl | h2
        · exact absurd hpd hnd
        · by_contra h3; exact hgap p h2 (by omega) hp
      · rw [mul_assoc, hdec]; exact hg
    · left
      refine ⟨hm1, ?_, hg⟩
      intro p hp hpd
      have h1 : q ≤ p := hmp p hp hpd
      rcases Nat.eq_or_lt_of_le h1 with rfl | h2
      · exact absurd hpd hqm
      · by_contra h3; exact hgap p h2 (by omega) hp
  · rintro (⟨hm1, hmp, hg⟩ | ⟨e, he, m', ⟨hm0, hmp, hg⟩, rfl⟩)
    · exact ⟨hm1, fun p hp hpd => le_trans hqQ.le (hmp p hp hpd), hg⟩
    · refine ⟨?_, ?_, by rw [← mul_assoc]; exact hg⟩
      · have : q ≤ q ^ e := by
          calc q = q ^ 1 := (pow_one q).symm
            _ ≤ q ^ e := Nat.pow_le_pow_right hq.pos he
        have : 2 ≤ q := hq.two_le
        nlinarith
      · intro p hp hpd
        rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
        · exact le_of_eq (Nat.prime_dvd_prime_iff_eq hp hq |>.mp (hp.dvd_of_dvd_pow h)).symm
        · exact le_trans hqQ.le (hmp p hp h)

theorem MS_disj {x q Q : ℕ} (hq : q.Prime) (hqQ : q < Q) : Disjoint (MS x Q) (U x q Q 1) := by
  rw [Set.disjoint_left]
  rintro m ⟨_, hmp, _⟩ ⟨e, he, hm⟩
  have := dvd_trans (dvd_pow_self q (by omega)) (Layer_dvd hm)
  exact not_dvd_of_primes hq hqQ hmp this

/-- Primes of `x * q^e` stay below `Q`. -/
theorem primes_mul_pow_lt {x q Q e : ℕ} (hq : q.Prime) (hqQ : q < Q)
    (hx : ∀ p, p.Prime → p ∣ x → p < q) : ∀ p, p.Prime → p ∣ x * q ^ e → p < Q := by
  intro p hp hpd
  rcases (Nat.Prime.dvd_mul hp).mp hpd with h | h
  · exact lt_trans (hx p hp h) hqQ
  · rw [(Nat.prime_dvd_prime_iff_eq hp hq).mp (hp.dvd_of_dvd_pow h)]; exact hqQ

theorem Layer_empty {x q Q e : ℕ} (hx0 : 0 < x) (hq : q.Prime) (hqQ : q < Q) (h11 : 11 ≤ Q)
    (hx : ∀ p, p.Prime → p ∣ x → p < q) (hG : G (x * q ^ e) < 1) : Layer x q Q e = ∅ := by
  rw [Set.eq_empty_iff_forall_notMem]
  rintro m ⟨m', ⟨hm0, hmp, hg⟩, rfl⟩
  have hco := coprime_of_sep (primes_mul_pow_lt (e := e) hq hqQ hx) hmp
  have := G_ext_le m' hm0 (fun p hp hpd => le_trans h11 (hmp p hp hpd)) (x * q ^ e)
    (Nat.mul_pos hx0 (pow_pos hq.pos e)) hco
  linarith

/-! ### The exponent loop and the DFS -/

theorem drop_cons {α : Type*} : ∀ (l : List α) (n : ℕ) (a : α) (t : List α), l.drop n = a :: t →
    (∃ h : n < l.length, l[n] = a) ∧ l.drop (n+1) = t
  | [], n, a, t, h => by simp at h
  | b :: l, 0, a, t, h => by simp at h; obtain ⟨rfl, rfl⟩ := h; simp
  | b :: l, n+1, a, t, h => by
    simp only [List.drop_succ_cons] at h
    obtain ⟨⟨h1, h2⟩, h3⟩ := drop_cons l n a t h
    exact ⟨⟨by simp; omega, by simpa using h2⟩, by simpa using h3⟩

/-- Common hypotheses at a node `x` processing the table entry `d`, followed by `d'`. -/
structure NodeCtx (x : ℕ) (s : St) (d d' : PEnt) : Prop where
  st : StOK x s
  ent : EntSem d
  lt : d.q < d'.q
  gap : Gap d.q d'.q
  below : ∀ p, p.Prime → p ∣ x → p < d.q

theorem NodeCtx.ndvd {x : ℕ} {s : St} {d d' : PEnt} (h : NodeCtx x s d d') : ¬ d.q ∣ x :=
  fun hd => by have := h.below d.q h.ent.prime hd; omega

theorem expFold_sound {f : ℕ} {ds' : List PEnt} {d' d : PEnt} {x : ℕ} {s : St}
    (IH : ∀ (s : St) (r : ℕ × ℕ) (x : ℕ), chkL f s (d' :: ds') = some r → StOK x s →
      (∀ p, p.Prime → p ∣ x → p < d'.q) → Summ (MS x d'.q) r)
    (hc : NodeCtx x s d d') :
    ∀ (ks : List (ℕ × ℕ)) (e : ℕ) (r : ℕ × ℕ),
      expFold (fun c' => chkL f c' (d' :: ds')) s d e ks = some r →
      d.ks.drop (e - 1) = ks → 1 ≤ e → Summ (U x d.q d'.q e) r := by
  have hq := hc.ent.prime
  have h11 : 11 ≤ d'.q := by have := hc.ent.ge11; have := hc.lt; omega
  intro ks
  induction ks with
  | nil =>
    intro e r h hdrop he
    simp only [expFold] at h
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
    rw [this]; exact Summ_empty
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
    simp only [expFold] at h
    rw [U_split]
    split_ifs at h with hlo hhi
    · -- member
      cases hrec : chkL f (child s d e k) (d' :: ds') with
      | none => rw [hrec] at h; simp at h
      | some a =>
        cases hnext : expFold (fun c' => chkL f c' (d' :: ds')) s d (e+1) ks with
        | none => rw [hrec, hnext] at h; simp at h
        | some b =>
          rw [hrec, hnext] at h
          cases h
          have hGe : 1 ≤ G (x * d.q ^ e) := by
            have : (1:ℝ) ≤ (gLo (child s d e k) : ℝ) / S := by
              rw [le_div_iff₀ S_pos, one_mul]; exact_mod_cast hlo
            linarith [hg.1]
          have ha := IH _ a _ hrec hst (primes_mul_pow_lt hq hc.lt hc.below)
          have hL : Summ (Layer x d.q d'.q e) (lift (d.q ^ e) a) :=
            Summ_lift (pow_pos hq.pos e) hGe ha
          exact Summ_union (U_disj hq hc.lt) hL (ih (e+1) b hnext hdrop' (by omega))
    · -- dead
      have hGlt : G (x * d.q ^ e) < 1 := by
        have : (gHi (child s d e k) : ℝ) / S < 1 := by
          rw [div_lt_one S_pos]; exact_mod_cast hhi
        linarith [hg.2]
      rw [Layer_empty hc.st.pos hq hc.lt h11 hc.below hGlt, Set.empty_union]
      exact ih (e+1) r h hdrop' (by omega)

theorem chkL_sound : ∀ (f : ℕ) (s : St) (d : PEnt) (ds : List PEnt) (r : ℕ × ℕ) (x : ℕ),
    chkL f s (d :: ds) = some r → TabOK (d :: ds) → StOK x s →
    (∀ p, p.Prime → p ∣ x → p < d.q) → Summ (MS x d.q) r := by
  intro f
  induction f with
  | zero => intro s d ds r x h; simp [chkL] at h
  | succ f IH =>
    intro s d ds r x h hT hs hx
    have hd : EntSem d := hT.1 d (List.mem_cons_self ..)
    have hq := hd.prime
    unfold chkL at h
    by_cases hcr : crude s d < S
    · rw [if_pos hcr] at h
      cases h
      have : MS x d.q = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro m ⟨hm1, hmp, hg⟩
        have h1 := crude_sound hs hd hx hm1 hmp
        have : (crude s d : ℝ) / S < 1 := by rw [div_lt_one S_pos]; exact_mod_cast hcr
        linarith
      rw [this]; exact Summ_empty
    rw [if_neg hcr] at h
    -- the next table entry
    cases ds with
    | nil =>
      exfalso
      cases hks : d.ks with
      | nil => rw [hks] at h; simp at h
      | cons k ks =>
        rw [hks] at h
        simp only at h
        cases f <;> simp [chkL] at h
    | cons d' ds' =>
    have hTd : TabOK (d' :: ds') :=
      ⟨fun z hz => hT.1 z (List.mem_cons_of_mem _ hz), hT.2.2⟩
    obtain ⟨hlt, hgap⟩ := hT.2.1
    have hc : NodeCtx x s d d' := ⟨hs, hd, hlt, hgap, hx⟩
    have h11 : 11 ≤ d'.q := by have := hd.ge11; omega
    have IH' : ∀ (s : St) (r : ℕ × ℕ) (x : ℕ), chkL f s (d' :: ds') = some r → StOK x s →
        (∀ p, p.Prime → p ∣ x → p < d'.q) → Summ (MS x d'.q) r :=
      fun s r x h hs hx => IH s d' ds' r x h hTd hs hx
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
      split_ifs at h with hlo hhi
      · cases hrec : chkL f (child s d 1 k) (d' :: ds') with
        | none => rw [hrec] at h; simp at h
        | some a =>
        cases hexp : expFold (fun c' => chkL f c' (d' :: ds')) s d 2 ks with
        | none => rw [hrec, hexp] at h; simp at h
        | some b =>
        cases hrest : chkL f s (d' :: ds') with
        | none => rw [hrec, hexp, hrest] at h; simp at h
        | some r' =>
        rw [hrec, hexp, hrest] at h
        cases h
        have hGe : 1 ≤ G (x * d.q ^ 1) := by
          have : (1:ℝ) ≤ (gLo (child s d 1 k) : ℝ) / S := by
            rw [le_div_iff₀ S_pos, one_mul]; exact_mod_cast hlo
          linarith [hg.1]
        have ha := IH' _ a _ hrec hst (primes_mul_pow_lt hq hlt hx)
        have hL : Summ (Layer x d.q d'.q 1) (lift (d.q ^ 1) a) :=
          Summ_lift (pow_pos hq.pos 1) hGe ha
        rw [pow_one] at hL
        have hU2 := expFold_sound IH' hc ks 2 b hexp (by rw [hks]; simp) (by norm_num)
        have hR := IH' s r' x hrest hs hxQ
        have hU1 : Summ (U x d.q d'.q 1) (comb (lift d.q a) b) := by
          rw [U_split]; exact Summ_union (U_disj hq hlt) hL hU2
        rw [Set.union_comm]
        exact Summ_union (MS_disj hq hlt).symm hU1 hR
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
        exact IH' s r x h hs hxQ

/-- List form of `chkL_sound`. -/
theorem chkL_sound_head {f : ℕ} {s : St} {T : List PEnt} {r : ℕ × ℕ} {x : ℕ} {d : PEnt}
    (h : chkL f s T = some r) (hT : TabOK T) (hs : StOK x s) (hd : T.head? = some d)
    (hx : ∀ p, p.Prime → p ∣ x → p < d.q) : Summ (MS x d.q) r := by
  cases T with
  | nil => simp at hd
  | cons d' ds =>
    simp only [List.head?_cons, Option.some.injEq] at hd
    subst hd
    exact chkL_sound f s d' ds r x h hT hs hx

end Paper60.FullScanWork.DFSSound
