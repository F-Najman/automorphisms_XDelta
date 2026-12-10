import Paper60.FullScanWork.DFSSound
import Paper60.FullScanWork.SmallEnt

/-! # Soundness of the small-prime DFS `chkS`

For a node `x` and a list `P` of admissible small primes, `MSS x P` is the set of
multipliers `m > 1` all of whose prime factors lie in `P` or are `≥ 11`, with `G(x m) ≥ 1`.
`chkS_sound` shows that a successful run of `chkS R s orc` returns the exact cardinality and
maximum of `MSS x (R.map p)`, provided every oracle entry is semantically correct (`OrcSem`). -/

namespace Paper60.FullScanWork.SmallSound

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs
open Paper60.FullScanWork.Checker Paper60.FullScanWork.Analytic
open Paper60.FullScanWork.FixedPoint Paper60.FullScanWork.NodeSound
open Paper60.FullScanWork.DFSSound Paper60.FullScanWork.CheckerS Paper60.FullScanWork.SmallEnt

def Adm (P : List ℕ) (m : ℕ) : Prop := ∀ q, q.Prime → q ∣ m → q ∈ P ∨ 11 ≤ q
def MSS (x : ℕ) (P : List ℕ) : Set ℕ := {m | 1 < m ∧ Adm P m ∧ 1 ≤ G (x * m)}
def M0S (y : ℕ) (P : List ℕ) : Set ℕ := {m | 0 < m ∧ Adm P m ∧ 1 ≤ G (y * m)}
def LayerS (x p : ℕ) (P : List ℕ) (e : ℕ) : Set ℕ := (fun m' => p ^ e * m') '' M0S (x * p ^ e) P
def US (x p : ℕ) (P : List ℕ) (e : ℕ) : Set ℕ := {m | ∃ e', e ≤ e' ∧ m ∈ LayerS x p P e'}

/-- The primes of the node `x` are small and not among the remaining primes `P`. -/
def Inv (x : ℕ) (P : List ℕ) : Prop := ∀ q, q.Prime → q ∣ x → q < 11 ∧ q ∉ P

def ChainP : List ℕ → Prop
  | [] => True
  | p :: P => p.Prime ∧ p < 11 ∧ p ∉ P ∧ ChainP P

/-- Every oracle entry is a correct summary of the large-prime subtree of its state. -/
def OrcSem (orc : Orc) : Prop :=
  ∀ z ∈ orc, ∀ x, StOK x z.1 → (∀ q, q.Prime → q ∣ x → q < 11) → Summ (MS x 11) z.2

noncomputable def Pr : List SEnt → ℝ
  | [] => 1
  | d :: ds => ((d.M : ℝ) / S) * Pr ds

theorem Pr_sound : ∀ ds : List SEnt, (∀ d ∈ ds, SEntSem d) → 1 ≤ Pr ds ∧ Pr ds ≤ (sfOf ds : ℝ) / S
  | [], _ => by
    simp only [Pr, sfOf]; rw [div_self S_pos.ne']; exact ⟨le_rfl, le_rfl⟩
  | d :: ds, h => by
    obtain ⟨h1, h2⟩ := Pr_sound ds (fun z hz => h z (List.mem_cons_of_mem _ hz))
    have hd := h d (List.mem_cons_self ..)
    have hM : (1:ℝ) ≤ (d.M : ℝ) / S := by
      rw [le_div_iff₀ S_pos, one_mul]; exact_mod_cast hd.M1
    refine ⟨?_, ?_⟩
    · simp only [Pr]; nlinarith
    · simp only [Pr, sfOf]; exact le_mulHi (by linarith) (by linarith) le_rfl h2

/-! ### Elementary helpers -/

theorem parts {y p e : ℕ} (hy : 0 < y) (hp : p.Prime) (hpy : ¬ p ∣ y) (he : e ≠ 0) :
    Real.log ((y * p ^ e : ℕ) : ℝ) = Real.log y + e * Real.log p ∧
    PF κf (y * p ^ e) = PF κf y * kappa p e ∧ PF αf (y * p ^ e) = PF αf y * αf p e ∧
    PF βf (y * p ^ e) = PF βf y * βf p e := by
  have hc := coprime_pow_of_not_dvd hp hpy e
  have h1 : y ≠ 0 := hy.ne'
  have h2 : p ^ e ≠ 0 := pow_ne_zero _ hp.ne_zero
  refine ⟨log_mul_pow hy hp.pos e, ?_, ?_, ?_⟩
  · simp only [PF_mul _ hc h1 h2, PF_pow _ hp he, κf]
  · simp only [PF_mul _ hc h1 h2, PF_pow _ hp he]
  · simp only [PF_mul _ hc h1 h2, PF_pow _ hp he]

theorem absorb {Λ : ℝ} (hΛ : 2 ≤ Λ) (p e : ℕ) :
    (Λ + e * Real.log p) * kappa p e ≤ Λ * theta p e := by
  rw [theta_eq]
  have hk := kappa_nonneg p e
  have hL := log_nat_nonneg p
  have he' : (0:ℝ) ≤ e := Nat.cast_nonneg e
  have h := mul_nonneg (mul_nonneg (mul_nonneg hk he') hL) (by linarith : (0:ℝ) ≤ Λ / 2 - 1)
  nlinarith [h]

theorem adm_of_cons {p m : ℕ} {P : List ℕ} (h : Adm (p :: P) m) (hpm : ¬ p ∣ m) : Adm P m := by
  intro q hq hqm
  rcases h q hq hqm with h1 | h1
  · rcases List.mem_cons.mp h1 with rfl | h2
    · exact absurd hqm hpm
    · exact Or.inl h2
  · exact Or.inr h1

theorem adm_dvd {m m' : ℕ} {P : List ℕ} (h : Adm P m) (hd : m' ∣ m) : Adm P m' :=
  fun q hq hqm => h q hq (dvd_trans hqm hd)

theorem Inv_tail {x p : ℕ} {P : List ℕ} (h : Inv x (p :: P)) : Inv x P :=
  fun q hq hqd => ⟨(h q hq hqd).1, fun hm => (h q hq hqd).2 (List.mem_cons_of_mem _ hm)⟩

theorem Inv_ndvd {x p : ℕ} {P : List ℕ} (h : Inv x (p :: P)) (hp : p.Prime) : ¬ p ∣ x :=
  fun hd => (h p hp hd).2 (List.mem_cons_self ..)

theorem Inv_mul_pow {x p e : ℕ} {P : List ℕ} (hx : Inv x (p :: P)) (hp : p.Prime) (hp11 : p < 11)
    (hpP : p ∉ P) : Inv (x * p ^ e) P := by
  intro q hq hqd
  rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
  · exact (Inv_tail hx) q hq h
  · have := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)
    subst this; exact ⟨hp11, hpP⟩

/-! ### The pruning bound -/

/-- Appending admissible primes multiplies the `κ`-part by at most `∏ M/S`. -/
theorem prune_real : ∀ (ds : List SEnt), (∀ d ∈ ds, SEntSem d) → ChainP (ds.map SEnt.p) →
    ∀ y, 0 < y → Inv y (ds.map SEnt.p) → ∀ m, 0 < m → Adm (ds.map SEnt.p) m →
    G (y * m) ≤ cG * (Real.log y + 2) * PF κf y * Pr ds + 7 * PF αf y + 6 * PF βf y
  | [], _, _, y, hy, hinv, m, hm, hadm => by
    have h11 : ∀ q, q.Prime → q ∣ m → 11 ≤ q := fun q hq hqd => by
      rcases hadm q hq hqd with h | h
      · simp at h
      · exact h
    have := G_ext_le m hm h11 y hy
      (coprime_of_sep (Q := 11) (fun q hq hqd => (hinv q hq hqd).1) h11)
    simp only [Pr, mul_one]; rw [G_eq] at this; exact this
  | d :: ds, hR, hch, y, hy, hinv, m, hm, hadm => by
    rw [List.map_cons] at hch hinv hadm
    have hd := hR d (List.mem_cons_self ..)
    have hR' : ∀ z ∈ ds, SEntSem z := fun z hz => hR z (List.mem_cons_of_mem _ hz)
    simp only [ChainP] at hch
    obtain ⟨hp, hp11, hpP, hch'⟩ := hch
    have IH := prune_real ds hR' hch'
    have hc0 := cG_pos.le
    have hK := PFκ_nonneg y
    have hA := PFα_nonneg y
    have hB := PFβ_nonneg y
    have hΛ : 2 ≤ Real.log y + 2 := by linarith [log_nat_nonneg y]
    have hP1 := (Pr_sound ds hR').1
    have hM : (1:ℝ) ≤ (d.M : ℝ) / S := by
      rw [le_div_iff₀ S_pos, one_mul]; exact_mod_cast hd.M1
    simp only [Pr]
    by_cases hpm : d.p ∣ m
    · have hm0 : m ≠ 0 := by omega
      have he : 1 ≤ m.factorization d.p := hp.factorization_pos_of_dvd hm0 hpm
      have hdec : d.p ^ m.factorization d.p * (m / d.p ^ m.factorization d.p) = m :=
        Nat.ordProj_mul_ordCompl_eq_self m d.p
      have hnd : ¬ d.p ∣ m / d.p ^ m.factorization d.p := Nat.not_dvd_ordCompl hp hm0
      have hadm'' : Adm (ds.map SEnt.p) (m / d.p ^ m.factorization d.p) :=
        adm_of_cons (adm_dvd hadm (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m d.p))) hnd
      generalize m.factorization d.p = e at he hdec hnd hadm''
      generalize m / d.p ^ e = m'' at hdec hnd hadm''
      subst hdec
      have hm'' : 0 < m'' := Nat.pos_of_ne_zero (fun h => by rw [h, mul_zero] at hm; omega)
      have hpy : ¬ d.p ∣ y := Inv_ndvd hinv hp
      have hinv' : Inv (y * d.p ^ e) (ds.map SEnt.p) := Inv_mul_pow hinv hp hp11 hpP
      have h1 := IH (y * d.p ^ e) (Nat.mul_pos hy (pow_pos hp.pos e)) hinv' m'' hm'' hadm''
      rw [← mul_assoc]
      obtain ⟨eL, eK, eA, eB⟩ := parts hy hp hpy (by omega : e ≠ 0)
      rw [eL, eK, eA, eB] at h1
      have k1 : (Real.log y + 2 + e * Real.log d.p) * kappa d.p e ≤
          (Real.log y + 2) * ((d.M : ℝ) / S) :=
        (absorb hΛ d.p e).trans (mul_le_mul_of_nonneg_left (hd.Mθ e he) (by linarith))
      have k2 := mul_le_mul_of_nonneg_left k1
        (mul_nonneg (mul_nonneg hc0 hK) (by linarith : (0:ℝ) ≤ Pr ds))
      have a1 := mul_le_mul_of_nonneg_left (αf_le_one hp.pos he) hA
      have b1 := mul_le_mul_of_nonneg_left (βf_le_one hp he) hB
      nlinarith [k2, a1, b1, h1]
    · have h1 := IH y hy (Inv_tail hinv) m hm (adm_of_cons hadm hpm)
      have k := mul_le_mul_of_nonneg_left (show Pr ds ≤ (d.M : ℝ) / S * Pr ds by nlinarith)
        (mul_nonneg (mul_nonneg hc0 (by linarith : (0:ℝ) ≤ Real.log y + 2)) hK)
      nlinarith [k, h1]

theorem pruneB_sound {ds : List SEnt} {y : ℕ} {c : St} {sf : ℕ} (hR : ∀ d ∈ ds, SEntSem d)
    (hch : ChainP (ds.map SEnt.p)) (hsf : Pr ds ≤ (sf : ℝ) / S) (hc : StOK y c)
    (hinv : Inv y (ds.map SEnt.p)) :
    ∀ m, 0 < m → Adm (ds.map SEnt.p) m → G (y * m) ≤ (pruneB c sf : ℝ) / S := by
  intro m hm hadm
  refine (prune_real ds hR hch y hc.pos hinv m hm hadm).trans ?_
  have hS := S_pos
  have hΛ : 0 ≤ Real.log y + 2 := by linarith [log_nat_nonneg y]
  have hc0 := cG_pos.le
  have hK := PFκ_nonneg y
  have hP0 : 0 ≤ Pr ds := by linarith [(Pr_sound ds hR).1]
  have t1 := le_mulHi (mul_nonneg (mul_nonneg hc0 hΛ) hK) hP0
    (le_mulHi (mul_nonneg hc0 hΛ) hK (le_mulHi hc0 hΛ le_cHi hc.L.2) hc.K.2) hsf
  unfold pruneB
  push_cast
  rw [add_div, add_div, mul_div_assoc, mul_div_assoc]
  linarith [hc.A.2, hc.B.2]

theorem stopB_sound {d : SEnt} {ds : List SEnt} {x e : ℕ} {s : St} {sf : ℕ} {r : SRec}
    (hR : ∀ z ∈ ds, SEntSem z) (hch : ChainP (d.p :: ds.map SEnt.p))
    (hsf : Pr ds ≤ (sf : ℝ) / S) (hs : StOK x s) (hinv : Inv x (d.p :: ds.map SEnt.p))
    (hr : RecSem d e r) :
    ∀ e', e < e' → ∀ m, 0 < m → Adm (ds.map SEnt.p) m →
      G (x * d.p ^ e' * m) ≤ (stopB s sf r : ℝ) / S := by
  intro e' he' m hm hadm
  simp only [ChainP] at hch
  obtain ⟨hp, hp11, hpP, hch'⟩ := hch
  have hpx : ¬ d.p ∣ x := Inv_ndvd hinv hp
  have h1 := prune_real ds hR hch' (x * d.p ^ e') (Nat.mul_pos hs.pos (pow_pos hp.pos e'))
    (Inv_mul_pow hinv hp hp11 hpP) m hm hadm
  obtain ⟨eL, eK, eA, eB⟩ := parts hs.pos hp hpx (by omega : e' ≠ 0)
  rw [eL, eK, eA, eB] at h1
  refine h1.trans ?_
  have hS := S_pos
  have hΛ2 : 2 ≤ Real.log x + 2 := by linarith [log_nat_nonneg x]
  have hc0 := cG_pos.le
  have hK := PFκ_nonneg x
  have hA := PFα_nonneg x
  have hB := PFβ_nonneg x
  have hP1 := (Pr_sound ds hR).1
  have hθ := hr.th e' he'
  have htt : (0:ℝ) ≤ (r.tth : ℝ) / S := by positivity
  have hta : (0:ℝ) ≤ (r.ta : ℝ) / S := by positivity
  have k1 : (Real.log x + 2 + e' * Real.log d.p) * kappa d.p e' ≤
      (Real.log x + 2) * ((r.tth : ℝ) / S) :=
    (absorb hΛ2 d.p e').trans (mul_le_mul_of_nonneg_left hθ (by linarith))
  have k2 := mul_le_mul_of_nonneg_left k1
    (mul_nonneg (mul_nonneg hc0 hK) (by linarith : (0:ℝ) ≤ Pr ds))
  have t1 := le_mulHi (x := cG * PF κf x * (Real.log x + 2) * ((r.tth : ℝ) / S)) (y := Pr ds)
    (mul_nonneg (mul_nonneg (mul_nonneg hc0 hK) (by linarith)) htt) (by linarith)
    (le_mulHi (mul_nonneg (mul_nonneg hc0 hK) (by linarith)) htt
      (le_mulHi (mul_nonneg hc0 hK) (by linarith) (le_mulHi hc0 hK le_cHi hs.K.2) hs.L.2) le_rfl)
    hsf
  have u1 := le_mulHi (x := 7 * PF αf x + 6 * PF βf x) (y := (r.ta : ℝ) / S)
    (by linarith) hta
    (show 7 * PF αf x + 6 * PF βf x ≤ ((7 * s.Ahi + 6 * s.Bhi : ℕ) : ℝ) / S by
      push_cast; rw [add_div, mul_div_assoc, mul_div_assoc]; linarith [hs.A.2, hs.B.2]) le_rfl
  obtain ⟨hα, hβ⟩ := hr.ta e' he'
  have v1 : 7 * (PF αf x * αf d.p e') + 6 * (PF βf x * βf d.p e') ≤
      (7 * PF αf x + 6 * PF βf x) * ((r.ta : ℝ) / S) := by
    nlinarith [mul_le_mul_of_nonneg_left hα hA, mul_le_mul_of_nonneg_left hβ hB]
  unfold stopB
  push_cast
  rw [add_div]
  nlinarith [k2, t1, u1, v1]

/-! ### Set decompositions -/

theorem MSS_nil (x : ℕ) : MSS x [] = MS x 11 := by
  ext m; simp [MSS, MS, Adm]

theorem M0S_eq_insert {y : ℕ} {P : List ℕ} (hG : 1 ≤ G y) : M0S y P = insert 1 (MSS y P) := by
  ext m
  simp only [M0S, MSS, Set.mem_insert_iff, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, hp, hg⟩
    rcases Nat.lt_or_ge 1 m with h | h
    · exact Or.inr ⟨h, hp, hg⟩
    · left; omega
  · rintro (rfl | ⟨h1, hp, hg⟩)
    · refine ⟨one_pos, ?_, by simpa using hG⟩
      intro q hq hqd; exact absurd (Nat.le_of_dvd one_pos hqd) (by have := hq.two_le; omega)
    · exact ⟨by omega, hp, hg⟩

theorem M0S_eq {y : ℕ} {P : List ℕ} (hG : G y < 1) : M0S y P = MSS y P := by
  ext m
  simp only [M0S, MSS, Set.mem_setOf_eq]
  constructor
  · rintro ⟨h0, hp, hg⟩
    refine ⟨?_, hp, hg⟩
    by_contra h1
    have : m = 1 := by omega
    subst this; rw [mul_one] at hg; linarith
  · rintro ⟨h1, hp, hg⟩; exact ⟨by omega, hp, hg⟩

theorem Summ_liftS {y qe : ℕ} {P : List ℕ} {a : ℕ × ℕ} (hqe : 0 < qe) (hG : 1 ≤ G y)
    (ha : Summ (MSS y P) a) : Summ ((fun m' => qe * m') '' M0S y P) (lift qe a) := by
  rw [M0S_eq_insert hG]
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have hinj : Function.Injective (fun m' : ℕ => qe * m') := fun u v h => by
    simpa [Nat.mul_left_cancel_iff hqe] using h
  have h1 : (1 : ℕ) ∉ MSS y P := fun h => by simp [MSS] at h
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

theorem Summ_shiftS {y qe : ℕ} {P : List ℕ} {a : ℕ × ℕ} (hqe : 0 < qe) (hG : G y < 1)
    (ha : Summ (MSS y P) a) : Summ ((fun m' => qe * m') '' M0S y P) (shift qe a) := by
  rw [M0S_eq hG]
  obtain ⟨ha1, ha2, ha3⟩ := ha
  have hinj : Function.Injective (fun m' : ℕ => qe * m') := fun u v h => by
    simpa [Nat.mul_left_cancel_iff hqe] using h
  refine ⟨?_, ?_, ?_⟩
  · rw [hinj.encard_image, ha1]; rfl
  · rintro m ⟨m', hm', rfl⟩
    exact Nat.mul_le_mul_left _ (ha2 m' hm')
  · rcases ha3 with h | ⟨h1, h2⟩
    · left; exact ⟨a.2, h, rfl⟩
    · right; rw [h1, Set.image_empty]; exact ⟨rfl, by simp [shift, h2]⟩

theorem US_split (x p : ℕ) (P : List ℕ) (e : ℕ) :
    US x p P e = LayerS x p P e ∪ US x p P (e+1) := by
  ext m
  simp only [US, Set.mem_union, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e', he', hm⟩
    rcases Nat.eq_or_lt_of_le he' with rfl | h
    · exact Or.inl hm
    · exact Or.inr ⟨e', h, hm⟩
  · rintro (hm | ⟨e', he', hm⟩)
    · exact ⟨e, le_rfl, hm⟩
    · exact ⟨e', by omega, hm⟩

theorem LayerS_dvd {x p e m : ℕ} {P : List ℕ} (h : m ∈ LayerS x p P e) : p ^ e ∣ m := by
  obtain ⟨m', _, rfl⟩ := h; exact dvd_mul_right _ _

theorem US_disj {x p e : ℕ} {P : List ℕ} (hp : p.Prime) (hpP : p ∉ P) (hp11 : p < 11) :
    Disjoint (LayerS x p P e) (US x p P (e+1)) := by
  rw [Set.disjoint_left]
  rintro m ⟨m', hm', rfl⟩ ⟨e', he', hm2⟩
  have h1 : p ^ (e+1) ∣ p ^ e * m' := dvd_trans (pow_dvd_pow p he') (LayerS_dvd hm2)
  rw [pow_succ] at h1
  have h2 : p ∣ m' := Nat.dvd_of_mul_dvd_mul_left (pow_pos hp.pos e) h1
  rcases hm'.2.1 p hp h2 with h | h
  · exact hpP h
  · omega

theorem MSS_split {x p : ℕ} {P : List ℕ} (hp : p.Prime) :
    MSS x (p :: P) = US x p P 1 ∪ MSS x P := by
  ext m
  simp only [MSS, US, LayerS, M0S, Set.mem_union, Set.mem_setOf_eq, Set.mem_image]
  constructor
  · rintro ⟨hm1, hadm, hg⟩
    by_cases hpm : p ∣ m
    · left
      have hm0 : m ≠ 0 := by omega
      have he : 1 ≤ m.factorization p := hp.factorization_pos_of_dvd hm0 hpm
      have hdec : p ^ m.factorization p * (m / p ^ m.factorization p) = m :=
        Nat.ordProj_mul_ordCompl_eq_self m p
      have hnd : ¬ p ∣ m / p ^ m.factorization p := Nat.not_dvd_ordCompl hp hm0
      refine ⟨m.factorization p, he, m / p ^ m.factorization p, ⟨?_, ?_, ?_⟩, hdec⟩
      · rcases Nat.eq_zero_or_pos (m / p ^ m.factorization p) with h | h
        · rw [h, mul_zero] at hdec; omega
        · exact h
      · exact adm_of_cons (adm_dvd hadm (Nat.div_dvd_of_dvd (Nat.ordProj_dvd m p))) hnd
      · rw [mul_assoc, hdec]; exact hg
    · right; exact ⟨hm1, adm_of_cons hadm hpm, hg⟩
  · rintro (⟨e, he, m', ⟨hm0, hadm, hg⟩, rfl⟩ | ⟨hm1, hadm, hg⟩)
    · refine ⟨?_, ?_, by rw [← mul_assoc]; exact hg⟩
      · have : p ≤ p ^ e := by
          calc p = p ^ 1 := (pow_one p).symm
            _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he
        have : 2 ≤ p := hp.two_le
        nlinarith
      · intro q hq hqd
        rcases (Nat.Prime.dvd_mul hq).mp hqd with h | h
        · left; rw [(Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow h)]
          exact List.mem_cons_self ..
        · rcases hadm q hq h with h1 | h1
          · left; exact List.mem_cons_of_mem _ h1
          · right; exact h1
    · refine ⟨hm1, ?_, hg⟩
      intro q hq hqd
      rcases hadm q hq hqd with h1 | h1
      · left; exact List.mem_cons_of_mem _ h1
      · right; exact h1

theorem MSS_disj {x p : ℕ} {P : List ℕ} (hp : p.Prime) (hpP : p ∉ P) (hp11 : p < 11) :
    Disjoint (US x p P 1) (MSS x P) := by
  rw [Set.disjoint_left]
  rintro m ⟨e, he, hm⟩ ⟨_, hadm, _⟩
  have := dvd_trans (dvd_pow_self p (by omega : e ≠ 0)) (LayerS_dvd hm)
  rcases hadm p hp this with h | h
  · exact hpP h
  · omega

/-! ### The DFS -/

theorem stBeq_sound {a b : St} (h : stBeq a b = true) : a = b := by
  cases a; cases b
  simp only [stBeq, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  subst h1 h2 h3 h4 h5 h6 h7 h8; rfl

theorem layerRes_sound {P : List ℕ} {x p e : ℕ} {c : St} {sf : ℕ} {orc o : Orc} {acc : ℕ × ℕ}
    {rec : St → Orc → Option ((ℕ × ℕ) × Orc)}
    (IH : ∀ (orc : Orc) (a : ℕ × ℕ) (o : Orc), rec c orc = some (a, o) → OrcSem orc →
      Summ (MSS (x * p ^ e) P) a ∧ OrcSem o)
    (hc : StOK (x * p ^ e) c) (hp : 0 < p)
    (hprune : ∀ m, 0 < m → Adm P m → G (x * p ^ e * m) ≤ (pruneB c sf : ℝ) / S)
    {qe : ℕ} (hqe : qe = p ^ e)
    (h : layerRes rec c sf qe orc = some (acc, o)) (horc : OrcSem orc) :
    Summ (LayerS x p P e) acc ∧ OrcSem o := by
  subst hqe
  have hS := S_pos
  unfold layerRes at h
  by_cases h1 : pruneB c sf < S
  · rw [if_pos h1] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    refine ⟨?_, horc⟩
    have : LayerS x p P e = ∅ := by
      rw [Set.eq_empty_iff_forall_notMem]
      rintro m ⟨m', ⟨hm0, hadm, hg⟩, rfl⟩
      have h2 := hprune m' hm0 hadm
      have : (pruneB c sf : ℝ) / S < 1 := by rw [div_lt_one hS]; exact_mod_cast h1
      linarith
    rw [this]; exact Summ_empty
  · rw [if_neg h1] at h
    cases hrec : rec c orc with
    | none => rw [hrec] at h; simp at h
    | some q =>
      obtain ⟨a, o1⟩ := q
      rw [hrec] at h
      obtain ⟨ha, ho1⟩ := IH orc a o1 hrec horc
      have hg := g_bounds hc
      by_cases h2 : S ≤ gLo c
      · simp only [if_pos h2, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hGe : 1 ≤ G (x * p ^ e) := by
          have : (1:ℝ) ≤ (gLo c : ℝ) / S := by
            rw [le_div_iff₀ hS, one_mul]; exact_mod_cast h2
          linarith [hg.1]
        exact ⟨Summ_liftS (pow_pos hp e) hGe ha, ho1⟩
      · by_cases h3 : gHi c < S
        · simp only [if_neg h2, if_pos h3, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          have hGlt : G (x * p ^ e) < 1 := by
            have : (gHi c : ℝ) / S < 1 := by rw [div_lt_one hS]; exact_mod_cast h3
            linarith [hg.2]
          exact ⟨Summ_shiftS (pow_pos hp e) hGlt ha, ho1⟩
        · simp [if_neg h2, if_neg h3] at h

theorem finS_stop {next : Orc → Option ((ℕ × ℕ) × Orc)} {acc : ℕ × ℕ} {o : Orc} {stop : Bool}
    (h : stop = true) : finS stop next acc o = some (acc, o) := by
  subst h; rfl

theorem finS_none {next : Orc → Option ((ℕ × ℕ) × Orc)} {acc : ℕ × ℕ} {o : Orc}
    (hn : next o = none) : finS false next acc o = none := by
  simp only [finS, Bool.false_eq_true, ↓reduceIte, hn]

theorem finS_go {next : Orc → Option ((ℕ × ℕ) × Orc)} {acc b : ℕ × ℕ} {o o2 : Orc}
    (hn : next o = some (b, o2)) : finS false next acc o = some (comb acc b, o2) := by
  simp only [finS, Bool.false_eq_true, ↓reduceIte, hn]

theorem popOrc_sound {s : St} {orc o : Orc} {a : ℕ × ℕ} (h : popOrc s orc = some (a, o)) :
    ∃ z, orc = z :: o ∧ z.1 = s ∧ z.2 = a := by
  cases orc with
  | nil => simp [popOrc] at h
  | cons z os =>
    simp only [popOrc] at h
    by_cases hb : stBeq z.1 s = true
    · rw [if_pos hb] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨z, rfl, stBeq_sound hb, rfl⟩
    · rw [if_neg hb] at h; simp at h

/- MOVED TO SmallDFS.lean
theorem expS_sound {d : SEnt} {ds : List SEnt} {x : ℕ} {s : St}
    (IH : ∀ (c : St) (y : ℕ) (orc : Orc) (a : ℕ × ℕ) (o : Orc), chkS ds c orc = some (a, o) →
      StOK y c → Inv y (ds.map SEnt.p) → OrcSem orc → Summ (MSS y (ds.map SEnt.p)) a ∧ OrcSem o)
    (hd : SEntSem d) (hR : ∀ z ∈ ds, SEntSem z) (hch : ChainP (d.p :: ds.map SEnt.p))
    (hs : StOK x s) (hinv : Inv x (d.p :: ds.map SEnt.p)) :
    ∀ (rs : List SRec) (e : ℕ) (orc : Orc) (a : ℕ × ℕ) (o : Orc), 1 ≤ e → RecsSem d e rs →
      expS (fun c o => chkS ds c o) s d (sfOf ds) e rs orc = some (a, o) → OrcSem orc →
      Summ (US x d.p (ds.map SEnt.p) e) a ∧ OrcSem o
  | [], e, orc, a, o, he, hrs, h, horc => by rw [expS] at h; cases h
  | r :: rs, e, orc, a, o, he, hrs, h, horc => by
    obtain ⟨hr, hrs'⟩ := hrs
    have hch' := hch
    simp only [ChainP] at hch'
    obtain ⟨hp, hp11, hpP, hch2⟩ := hch'
    have hpx : ¬ d.p ∣ x := Inv_ndvd hinv hp
    have hsf := (Pr_sound ds hR).2
    have hc : StOK (x * d.p ^ e) (child s (toPEnt d) e (r.kLo, r.kHi)) :=
      child_ok_gen hs hp hd.lg hpx he hr.k
    have hinv' : Inv (x * d.p ^ e) (ds.map SEnt.p) := Inv_mul_pow hinv hp hp11 hpP
    cases hl : layerRes (fun c o => chkS ds c o) (child s (toPEnt d) e (r.kLo, r.kHi)) (sfOf ds)
        (d.p ^ e) orc with
    | none => simp [expS, hl] at h
    | some p1 =>
      obtain ⟨acc, o1⟩ := p1
      simp only [expS, hl] at h
      obtain ⟨hL, ho1⟩ := layerRes_sound (P := ds.map SEnt.p)
        (fun orc a o h ho => IH (child s (toPEnt d) e (r.kLo, r.kHi)) (x * d.p ^ e) orc a o h hc
          hinv' ho)
        hc hd.prime.pos (pruneB_sound hR hch2 hsf hc hinv') hl horc
      rw [US_split]
      cases hst : decide (stopB s (sfOf ds) r < S) with
      | true =>
        rw [hst, finS_stop rfl] at h
        simp only [Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        have hstop' : stopB s (sfOf ds) r < S := of_decide_eq_true hst
        have hE : US x d.p (ds.map SEnt.p) (e+1) = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          rintro m ⟨e', he', m', ⟨hm0, hadm, hg⟩, rfl⟩
          have h1 := stopB_sound hR hch hsf hs hinv hr e' (by omega) m' hm0 hadm
          have : (stopB s (sfOf ds) r : ℝ) / S < 1 := by
            rw [div_lt_one S_pos]; exact_mod_cast hstop'
          linarith
        rw [hE, Set.union_empty]; exact ⟨hL, ho1⟩
      | false =>
        rw [hst] at h
        cases hn : expS (fun c o => chkS ds c o) s d (sfOf ds) (e+1) rs o1 with
        | none => rw [finS_none hn] at h; cases h
        | some p2 =>
          obtain ⟨b, o2⟩ := p2
          rw [finS_go hn] at h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, rfl⟩ := h
          obtain ⟨hb, ho2⟩ := expS_sound IH hd hR hch hs hinv rs (e+1) o1 b o2 (by omega) hrs' hn ho1
          exact ⟨Summ_union (US_disj hp hpP hp11) hL hb, ho2⟩

theorem chkS_sound : ∀ (R : List SEnt), (∀ d ∈ R, SEntSem d) → ChainP (R.map SEnt.p) →
    ∀ (s : St) (x : ℕ) (orc : Orc) (a : ℕ × ℕ) (o : Orc), chkS R s orc = some (a, o) →
    StOK x s → Inv x (R.map SEnt.p) → OrcSem orc → Summ (MSS x (R.map SEnt.p)) a ∧ OrcSem o
  | [], _, _, s, x, orc, a, o, h, hs, hinv, horc => by
    have hx11 : ∀ q, q.Prime → q ∣ x → q < 11 := fun q hq hqd => (hinv q hq hqd).1
    rw [List.map_nil, MSS_nil]
    rw [chkS] at h
    by_cases hg : gHi s < S
    · rw [if_pos hg] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      refine ⟨?_, horc⟩
      have : MS x 11 = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro m ⟨hm1, hmp, hgm⟩
        have h1 := G_ext_le m (by omega) hmp x hs.pos (coprime_of_sep hx11 hmp)
        have h2 := (g_bounds hs).2
        have : (gHi s : ℝ) / S < 1 := by rw [div_lt_one S_pos]; exact_mod_cast hg
        linarith
      rw [this]; exact Summ_empty
    · rw [if_neg hg] at h
      obtain ⟨z, rfl, hz, rfl⟩ := popOrc_sound h
      refine ⟨horc z (List.mem_cons_self ..) x (by rw [hz]; exact hs) hx11, ?_⟩
      exact fun w hw => horc w (List.mem_cons_of_mem _ hw)
  | d :: ds, hR, hch, s, x, orc, a, o, h, hs, hinv, horc => by
    have hd := hR d (List.mem_cons_self ..)
    have hR' : ∀ z ∈ ds, SEntSem z := fun z hz => hR z (List.mem_cons_of_mem _ hz)
    rw [List.map_cons] at hch hinv ⊢
    have hch' := hch
    simp only [ChainP] at hch'
    obtain ⟨hp, hp11, hpP, hch2⟩ := hch'
    have IH := chkS_sound ds hR' hch2
    cases hexp : expS (fun c o => chkS ds c o) s d (sfOf ds) 1 d.recs orc with
    | none => simp [chkS, hexp] at h
    | some q =>
      obtain ⟨a1, o1⟩ := q
      cases hrest : chkS ds s o1 with
      | none => simp [chkS, hexp, hrest] at h
      | some q2 =>
        obtain ⟨b, o2⟩ := q2
        simp only [chkS, hexp, hrest, Option.some.injEq, Prod.mk.injEq] at h
        obtain ⟨rfl, rfl⟩ := h
        obtain ⟨ha, ho1⟩ := expS_sound IH hd hR' hch hs hinv d.recs 1 orc a1 o1 le_rfl hd.recs
          hexp horc
        obtain ⟨hb, ho2⟩ := IH s x o1 b o2 hrest hs (Inv_tail hinv) ho1
        rw [MSS_split hp]
        exact ⟨Summ_union (MSS_disj hp hpP hp11) ha hb, ho2⟩
-/

end Paper60.FullScanWork.SmallSound
