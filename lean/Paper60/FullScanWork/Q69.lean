import Paper60.FullScanWork.Bound69

/-! # A faster evaluator of the selection-free bound

Same bound as `Bound69.dsum`, but
* primes whose local table does not depend on the splitting (`t₀ = t₁`, "flat") carry no Euler
  residue: their contribution (`t₂` if `p ∣ d`, else `t₀`) is accumulated in a multiplier `m`;
* every recursion is written with `List.rec` (no `brecOn`), which the kernel unfolds cheaply. -/

namespace Paper60.FullScanWork.Q69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Local69 Check69 Fast69 Disc69 Fac69 Cls69 ClassBound69 Nrm69 Bound69

/-- Value of a non-flat odd prime at a discriminant with Euler residue `r` (of the squarefree
part) and weight `w`. -/
def vQ (o : OD) (r w : Nat) : Nat :=
  cond (Nat.beq r 0) o.t2 (cond (Nat.beq (Nat.mod (Nat.mul r w) o.p) 1) o.t0 o.t1)

/-- `a · ∏ vQ` over the non-flat primes. -/
def qb (k : Nat) (cs : List OD) : List Nat → Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat) (fun _ a => a)
    (fun o _ ih rs a => List.casesOn (motive := fun _ => Nat) rs a
      (fun r rs' => ih rs' (Nat.mul a (vQ o r (wOf o k))))) cs

/-- The 2-adic data. -/
structure TW where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  a4 : Nat
  s8 : Nat
  b4 : Bool
  b8 : Bool

def mkTW (n : Nat) (two : Option FE) : TW :=
  match two with
  | none => ⟨1, 1, 1, 1, 1, 0, false, false⟩
  | some f => ⟨getI f.t 0, getI f.t 1, getI f.t 2, getI f.t 3, getI f.t 4, f.sq,
      Nat.beq (Nat.mod n 4) 0, Nat.beq (Nat.mod n 8) 0⟩

/-- `hb D s L` is a class-number bound used at the discriminant `D` (with `√D ≤ s/2^128`,
`D < 2^L`). -/
def lfQ (hb : Nat → Nat → Nat → Nat) (tw : TW) (cs : List OD) (rs : List Nat) (d sq L m : Nat) :
    Nat :=
  Nat.add
    (cond (Nat.beq (Nat.mod d 4) 3)
      (Nat.mul (hb d sq L) (qb 1 cs rs (Nat.mul m (cond (Nat.beq (Nat.mod d 8) 7) tw.a0 tw.a1))))
      (cond tw.b4 (Nat.mul (hb (Nat.mul 4 d) (Nat.mul 2 sq) (Nat.add L 2))
        (qb 4 cs rs (Nat.mul m tw.a2))) 0))
    (cond tw.b8
      (Nat.mul (hb (Nat.mul 8 d) (mulHi sq tw.s8) (Nat.add L 3))
        (qb 8 cs rs (Nat.mul m (cond (Nat.beq (Nat.mod d 4) 1) tw.a4 tw.a3)))) 0)

def zq (cs : List OD) : List Nat → List Nat → List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat → List Nat) (fun _ _ => [])
    (fun o _ ih rs cl => List.casesOn (motive := fun _ => List Nat) rs []
      (fun r rs' => List.casesOn (motive := fun _ => List Nat) cl []
        (fun c cl' => Nat.mod (Nat.mul r c) o.p :: ih rs' cl'))) cs

/-- Enumeration entry of an odd prime: `ex`/`inc` are the flat factors (`1` if not flat),
`col` the Euler residues of `p` at the non-flat primes. -/
structure OA where
  p : Nat
  sq : Nat
  lb : Nat
  ex : Nat
  inc : Nat
  col : List Nat

def enQ (hb : Nat → Nat → Nat → Nat) (tw : TW) (cs : List OD) (l : List OA) :
    List Nat → Nat → Nat → Nat → Nat → Nat :=
  List.rec (motive := fun _ => List Nat → Nat → Nat → Nat → Nat → Nat)
    (fun rs d sq L m => lfQ hb tw cs rs d sq L m)
    (fun f _ ih rs d sq L m =>
      Nat.add (ih rs d sq L (Nat.mul m f.ex))
        (ih (zq cs rs f.col) (Nat.mul d f.p) (mulHi sq f.sq) (tighten (Nat.mul d f.p) (Nat.add L f.lb))
          (Nat.mul m f.inc))) l

def isFlat (f : FE) : Bool := Nat.beq (getI f.t 0) (getI f.t 1)

def toOA (cs : List OD) (g : FE) : OA :=
  ⟨g.p, g.sq, g.lb, cond (isFlat g) (getI g.t 0) 1, cond (isFlat g) (getI g.t 2) 1, colOf cs g⟩

def chars (odds : List FE) : List FE := odds.filter fun f => !isFlat f

def dsQ (hb : Nat → Nat → Nat → Nat) (n : Nat) (two : Option FE) (odds : List FE) : Nat :=
  let cs := (chars odds).map mkOD
  enQ hb (mkTW n two) cs (odds.map (toOA cs)) (cs.map fun _ => 1) 1 SK 1 1

/-- The Lemma 6.5 class-number bound. -/
def hbF (_D s L : Nat) : Nat := H s L

/-- Validity of a class-number bound function. -/
def HB (hb : ℕ → ℕ → ℕ → ℕ) : Prop :=
  ∀ D s L : ℕ, Int.IsFundamentalDiscr (-(D:ℤ)) → D * SK * SK ≤ s * s → D < 2 ^ L →
    classBound D ≤ hb D s L

theorem hbF_ok : HB hbF := fun _ _ _ hf hs hL => classBound_le_H hf hs hL

/-! ## Soundness -/

theorem qb_nil (k : ℕ) (rs : List ℕ) (a : ℕ) : qb k [] rs a = a := rfl
theorem qb_cons (k : ℕ) (o : OD) (os : List OD) (r : ℕ) (rs : List ℕ) (a : ℕ) :
    qb k (o :: os) (r :: rs) a = qb k os rs (a * vQ o r (wOf o k)) := rfl
theorem zq_cons (o : OD) (os : List OD) (r : ℕ) (rs : List ℕ) (c : ℕ) (cl : List ℕ) :
    zq (o :: os) (r :: rs) (c :: cl) = (r * c % o.p) :: zq os rs cl := rfl
theorem zq_nil (rs cl : List ℕ) : zq [] rs cl = [] := rfl
section
variable (hb : ℕ → ℕ → ℕ → ℕ)

theorem enQ_nil (tw : TW) (cs : List OD) (rs : List ℕ) (d sq L m : ℕ) :
    enQ hb tw cs [] rs d sq L m = lfQ hb tw cs rs d sq L m := rfl
theorem enQ_cons (tw : TW) (cs : List OD) (f : OA) (l : List OA) (rs : List ℕ) (d sq L m : ℕ) :
    enQ hb tw cs (f :: l) rs d sq L m =
      enQ hb tw cs l rs d sq L (m * f.ex) +
        enQ hb tw cs l (zq cs rs f.col) (d * f.p) (mulHi sq f.sq) (tighten (d * f.p) (L + f.lb))
          (m * f.inc) := rfl
end

theorem res_zero {p d k D : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hk : k = 1 ∨ k = 4 ∨ k = 8)
    (hD : D = k * d) : d ^ ((p - 1) / 2) % p = 0 ↔ D % p = 0 := by
  have h3 : 3 ≤ p := by have := hp.two_le; omega
  have hh : (p - 1) / 2 ≠ 0 := by omega
  rw [← Nat.dvd_iff_mod_eq_zero, ← Nat.dvd_iff_mod_eq_zero, hD]
  have hk2 : Nat.Coprime p k := by
    have hc2 : Nat.Coprime p 2 := (Nat.coprime_primes hp Nat.prime_two).mpr hp2
    rcases hk with rfl | rfl | rfl
    · exact Nat.coprime_one_right _
    · exact Nat.Coprime.pow_right 2 hc2
    · exact Nat.Coprime.pow_right 3 hc2
  rw [hk2.dvd_mul_left]
  exact ⟨fun h => hp.dvd_of_dvd_pow h, fun h => dvd_pow h hh⟩

theorem vQ_eq {f : FE} (hp : f.p.Prime) (hp2 : f.p ≠ 2) {k d D : ℕ} (hk : k = 1 ∨ k = 4 ∨ k = 8)
    (hD : D = k * d) :
    vQ (mkOD f) (d ^ ((f.p - 1) / 2) % f.p) (wOf (mkOD f) k) = getI f.t (clsOf f.p D) := by
  rw [← val_eq hp hp2 hk hD]
  have hz := res_zero hp hp2 hk hD
  unfold vQ val
  simp only [beq_d, cond_d, decide_eq_true_eq, mod_d, mul_d, mkOD_p]
  by_cases h0 : D % f.p = 0
  · rw [if_pos (hz.mpr h0), if_pos h0]
  · rw [if_neg (fun h => h0 (hz.mp h)), if_neg h0]

theorem qb_eq {k d D : ℕ} (hk : k = 1 ∨ k = 4 ∨ k = 8) (hD : D = k * d) :
    ∀ (chs : List FE), OddOK chs → ∀ a : ℕ,
      qb k (chs.map mkOD) ((chs.map mkOD).map fun o => d ^ o.h % o.p) a =
        a * (chs.map fun f => getI f.t (clsOf f.p D)).prod
  | [], _, a => by simp [qb_nil]
  | f :: chs, hO, a => by
    have hf := hO f (by simp)
    simp only [List.map_cons, qb_cons, List.prod_cons]
    rw [qb_eq hk hD chs (fun g hg => hO g (by simp [hg])), mkOD_h, mkOD_p, vQ_eq hf.1 hf.2 hk hD]
    ring

theorem zq_eq (d g : ℕ) : ∀ ods : List OD, (∀ o ∈ ods, o.h < 2 ^ o.p) →
    zq ods (ods.map fun o => d ^ o.h % o.p) (ods.map fun o => pw o.p g o.h o.p) =
      ods.map fun o => (d * g) ^ o.h % o.p
  | [], _ => rfl
  | o :: ods, hh => by
    simp only [List.map_cons, zq_cons]
    rw [zq_eq d g ods (fun o' ho' => hh o' (by simp [ho'])), pw_eq _ _ _ _ (hh o (by simp))]
    simp only [List.cons.injEq, and_true]
    rw [← Nat.mul_mod, mul_pow]

def exF (g : FE) : ℕ := cond (isFlat g) (getI g.t 0) 1
def incF (g : FE) : ℕ := cond (isFlat g) (getI g.t 2) 1

/-- Flat product of the primes of `P` at the squarefree part `d`. -/
def flatP (P : List FE) (d : ℕ) : ℕ := (P.map fun g => if g.p ∣ d then incF g else exF g).prod

theorem odd_cls_lt {p D : ℕ} (hp2 : p ≠ 2) (h : D % p ≠ 0) : clsOf p D = 0 ∨ clsOf p D = 1 := by
  unfold clsOf; rw [if_neg hp2, if_neg h]; split_ifs <;> simp

theorem elem_split {f : FE} (hp : f.p.Prime) (hp2 : f.p ≠ 2) {k d D : ℕ}
    (hk : k = 1 ∨ k = 4 ∨ k = 8) (hD : D = k * d) :
    getI f.t (clsOf f.p D) =
      (if f.p ∣ d then incF f else exF f) * (if isFlat f then 1 else getI f.t (clsOf f.p D)) := by
  have hz := res_zero hp hp2 hk hD
  have hdiv : f.p ∣ d ↔ D % f.p = 0 := by
    rw [← hz, ← Nat.dvd_iff_mod_eq_zero]
    have hh : (f.p - 1) / 2 ≠ 0 := by have := hp.two_le; omega
    exact ⟨fun h => dvd_pow h hh, fun h => hp.dvd_of_dvd_pow h⟩
  unfold incF exF
  cases hfl : isFlat f
  · simp
  · simp only [cond_true, if_true, mul_one]
    have hfl' : getI f.t 0 = getI f.t 1 := by
      unfold isFlat at hfl; simpa [beq_d] using hfl
    by_cases hd : f.p ∣ d
    · rw [if_pos hd]
      have : clsOf f.p D = 2 := by unfold clsOf; rw [if_neg hp2, if_pos (hdiv.mp hd)]
      rw [this]
    · rw [if_neg hd]
      rcases odd_cls_lt hp2 (fun h => hd (hdiv.mpr h)) with h | h <;> rw [h]
      exact hfl'.symm

theorem prod_flat_filter (g : FE → ℕ) : ∀ l : List FE,
    (l.map fun f => if isFlat f then 1 else g f).prod = ((chars l).map g).prod
  | [] => rfl
  | f :: l => by
    have ih := prod_flat_filter g l
    unfold chars at ih ⊢
    cases hf : isFlat f <;> simp [hf, List.filter_cons, ih]

theorem odds_split {odds : List FE} (hO : OddOK odds) {k d D : ℕ} (hk : k = 1 ∨ k = 4 ∨ k = 8)
    (hD : D = k * d) :
    (odds.map fun f => getI f.t (clsOf f.p D)).prod =
      flatP odds d * ((chars odds).map fun f => getI f.t (clsOf f.p D)).prod := by
  rw [← prod_flat_filter, flatP, ← List.prod_map_mul]
  congr 1
  apply List.map_congr_left
  intro f hf
  exact elem_split (hO f hf).1 (hO f hf).2 hk hD

theorem chars_odd {odds : List FE} (hO : OddOK odds) : OddOK (chars odds) := fun f hf =>
  hO f (List.mem_of_mem_filter hf)

/-- The residue list of the non-flat primes at `d`. -/
abbrev resQ (odds : List FE) (d : ℕ) : List ℕ := ((chars odds).map mkOD).map fun o => d ^ o.h % o.p

theorem termQ_ge {hb : ℕ → ℕ → ℕ → ℕ} (hH : HB hb) {two : Option FE} {odds : List FE}
    (hO : OddOK odds) {k d D s L a : ℕ}
    (hk : k = 1 ∨ k = 4 ∨ k = 8) (hD : D = k * d) (hf : Int.IsFundamentalDiscr (-(D:ℤ)))
    (hs : D * SK * SK ≤ s * s) (hL : D < 2 ^ L) (ha : P2 two D = a) :
    classBound D * Pfull two odds D ≤
      hb D s L * qb k ((chars odds).map mkOD) (resQ odds d) (flatP odds d * a) := by
  unfold Pfull
  rw [qb_eq hk hD (chars odds) (chars_odd hO), odds_split hO hk hD, ha]
  have e : a * (flatP odds d * ((chars odds).map fun f => getI f.t (clsOf f.p D)).prod) =
      flatP odds d * a * ((chars odds).map fun f => getI f.t (clsOf f.p D)).prod := by ring
  rw [e]
  exact Nat.mul_le_mul_right _ (hH D s L hf hs hL)

theorem lfQ_unfold (hb : ℕ → ℕ → ℕ → ℕ) (tw : TW) (cs : List OD) (rs : List ℕ) (d sq L m : ℕ) :
    lfQ hb tw cs rs d sq L m =
      (if d % 4 = 3 then hb d sq L * qb 1 cs rs (m * (if d % 8 = 7 then tw.a0 else tw.a1))
        else if tw.b4 = true then hb (4 * d) (2 * sq) (L + 2) * qb 4 cs rs (m * tw.a2) else 0) +
      (if tw.b8 = true then
        hb (8 * d) (mulHi sq tw.s8) (L + 3) * qb 8 cs rs (m * (if d % 4 = 1 then tw.a4 else tw.a3))
        else 0) := by
  unfold lfQ
  simp only [add_d, mul_d, mod_d, beq_d, cond_d, decide_eq_true_eq]

theorem lfQ_ge {hb : ℕ → ℕ → ℕ → ℕ} (hH : HB hb) {n : ℕ} {two : Option FE} {odds : List FE}
    (hO : OddOK odds)
    (htwo : ∀ f, two = some f → f.p = 2 ∧ 8 * SK * SK ≤ f.sq * f.sq)
    (hnone : two = none → n % 2 = 1)
    {d sq L : ℕ} (hsq : d * SK * SK ≤ sq * sq) (hL : d < 2 ^ L)
    (hfund : ∀ D ∈ variants n d, Int.IsFundamentalDiscr (-(D:ℤ))) :
    Phi n two odds d ≤
      lfQ hb (mkTW n two) ((chars odds).map mkOD) (resQ odds d) d sq L (flatP odds d) := by
  have hv1 : d % 4 = 3 → Int.IsFundamentalDiscr (-(d:ℤ)) := fun h =>
    hfund d (by simp [variants, h])
  have hv4 : d % 4 = 1 ∧ n % 4 = 0 → Int.IsFundamentalDiscr (-((4*d : ℕ):ℤ)) := fun h =>
    hfund (4*d) (by simp [variants, h])
  have hv8 : n % 8 = 0 → Int.IsFundamentalDiscr (-((8*d : ℕ):ℤ)) := fun h =>
    hfund (8*d) (by simp [variants, h])
  have hsq4 : (4 * d) * SK * SK ≤ (2 * sq) * (2 * sq) := by nlinarith
  have hL4 : 4 * d < 2 ^ (L + 2) := by rw [pow_add]; omega
  have hL8 : 8 * d < 2 ^ (L + 3) := by rw [pow_add]; omega
  rw [lfQ_unfold]
  unfold Phi variants
  simp only [List.map_append, List.sum_append, sum_ite_single]
  cases two with
  | none =>
    have hn := hnone rfl
    have h4 : ¬ (d % 4 = 1 ∧ n % 4 = 0) := fun h => by omega
    have h8 : ¬ n % 8 = 0 := by omega
    rw [if_neg h4, if_neg h8]
    simp only [mkTW, Bool.false_eq_true, if_false, add_zero]
    by_cases h3 : d % 4 = 3
    · rw [if_pos h3, if_pos h3]
      exact termQ_ge hH hO (Or.inl rfl) (by ring) (hv1 h3) hsq hL (by simp [P2])
    · rw [if_neg h3, if_neg h3]
  | some f =>
    obtain ⟨-, hf8⟩ := htwo f rfl
    simp only [mkTW, beq_d, mod_d, decide_eq_true_eq]
    apply Nat.add_le_add
    · by_cases h3 : d % 4 = 3
      · have h4 : ¬ (d % 4 = 1 ∧ n % 4 = 0) := fun h => by omega
        rw [if_pos h3, if_neg h4, if_pos h3, Nat.add_zero]
        refine termQ_ge hH hO (Or.inl rfl) (by ring) (hv1 h3) hsq hL ?_
        simp only [P2, cls2, beq_d, mod_d, div_d, cond_d, decide_eq_true_eq]
        split_ifs <;> first | rfl | omega
      · rw [if_neg h3, if_neg h3, Nat.zero_add]
        by_cases h4 : d % 4 = 1 ∧ n % 4 = 0
        · rw [if_pos h4, if_pos h4.2]
          refine termQ_ge hH hO (Or.inr (Or.inl rfl)) rfl (hv4 h4) hsq4 hL4 ?_
          simp only [P2, cls2, beq_d, mod_d, div_d, cond_d, decide_eq_true_eq]
          split_ifs <;> first | rfl | omega
        · rw [if_neg h4]; exact Nat.zero_le _
    · by_cases h8 : n % 8 = 0
      · rw [if_pos h8, if_pos h8]
        refine termQ_ge hH hO (Or.inr (Or.inr rfl)) rfl (hv8 h8) ?_ hL8 ?_
        · have := mulHi_sq hsq hf8; rw [show 8 * d = d * 8 by ring]; exact this
        · simp only [P2, cls2, beq_d, mod_d, div_d, cond_d, decide_eq_true_eq]
          split_ifs <;> first | rfl | omega
      · rw [if_neg h8]; exact Nat.zero_le _

theorem flatP_append_one (P : List FE) (f : FE) (d : ℕ) :
    flatP (P ++ [f]) d = flatP P d * (if f.p ∣ d then incF f else exF f) := by
  simp [flatP, List.map_append, List.prod_append]

theorem flatP_congr {P : List FE} {d d' : ℕ} (h : ∀ g ∈ P, (g.p ∣ d ↔ g.p ∣ d')) :
    flatP P d = flatP P d' := by
  unfold flatP
  congr 1
  apply List.map_congr_left
  intro g hg
  by_cases h1 : g.p ∣ d
  · rw [if_pos h1, if_pos ((h g hg).mp h1)]
  · rw [if_neg h1, if_neg (fun h2 => h1 ((h g hg).mpr h2))]

theorem dvd_mul_prime_iff {g q d : ℕ} (hg : g.Prime) (hq : q.Prime) (hne : g ≠ q) :
    g ∣ d * q ↔ g ∣ d := by
  constructor
  · intro h
    rcases (Nat.Prime.dvd_mul hg).mp h with h1 | h1
    · exact h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hg hq).mp h1) hne
  · intro h; exact Dvd.dvd.mul_right h q

theorem enQ_ge {hb : ℕ → ℕ → ℕ → ℕ} (hH : HB hb) {n : ℕ} {two : Option FE} {odds : List FE}
    (hO : OddOK odds)
    (htwo : ∀ f, two = some f → f.p = 2 ∧ 8 * SK * SK ≤ f.sq * f.sq)
    (hnone : two = none → n % 2 = 1) (hnd : (odds.map FE.p).Nodup) :
    ∀ (l P : List FE), P ++ l = odds → (∀ f ∈ l, SqOK f) → ∀ (d sq L : ℕ),
      d * SK * SK ≤ sq * sq → d < 2 ^ L → (∀ f ∈ l, ¬ f.p ∣ d) →
      (∀ x ∈ (l.map FE.p).sublists, ∀ D ∈ variants n (d * x.prod),
        Int.IsFundamentalDiscr (-(D:ℤ))) →
      ((l.map FE.p).sublists.map fun x => Phi n two odds (d * x.prod)).sum ≤
        enQ hb (mkTW n two) ((chars odds).map mkOD) (l.map (toOA ((chars odds).map mkOD)))
          (resQ odds d) d sq L (flatP P d)
  | [], P, hP, _, d, sq, L, hsq, hL, _, hf => by
    simp only [List.append_nil] at hP
    subst hP
    simp only [List.map_nil, List.sublists_nil, List.map_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero, enQ_nil]
    exact lfQ_ge hH hO htwo hnone hsq hL (by simpa using hf [] (by simp))
  | f :: l, P, hP, hl, d, sq, L, hsq, hL, hnd0, hf => by
    have hfl := hl f (by simp)
    have hl' : ∀ g ∈ l, SqOK g := fun g hg => hl g (by simp [hg])
    have hfo : f ∈ odds := by rw [← hP]; simp
    have hfp := (hO f hfo).1
    -- distinctness
    have hnd' : ((P ++ f :: l).map FE.p).Nodup := by rw [hP]; exact hnd
    simp only [List.map_append, List.map_cons] at hnd'
    have hdis := List.nodup_append.mp hnd'
    have hPne : ∀ g ∈ P, g.p ≠ f.p := by
      intro g hg he
      have h1 : g.p ∈ P.map FE.p := List.mem_map.mpr ⟨g, hg, rfl⟩
      have h2 : f.p ∈ f.p :: l.map FE.p := List.mem_cons_self ..
      exact (hdis.2.2 _ h1 _ h2) he
    have hlne : ∀ g ∈ l, g.p ≠ f.p := by
      intro g hg he
      have h3 := (List.nodup_cons.mp hdis.2.1).1
      exact h3 (he ▸ List.mem_map.mpr ⟨g, hg, rfl⟩)
    have hP' : (P ++ [f]) ++ l = odds := by rw [← hP]; simp
    simp only [List.map_cons, List.sublists_cons, List.bind_eq_flatMap] at hf ⊢
    rw [sum_flatMap_pair, enQ_cons]
    apply Nat.add_le_add
    · -- `f` excluded
      have hm : flatP P d * (toOA ((chars odds).map mkOD) f).ex = flatP (P ++ [f]) d := by
        rw [flatP_append_one, if_neg (hnd0 f (by simp))]; rfl
      rw [hm]
      apply enQ_ge hH hO htwo hnone hnd l (P ++ [f]) hP' hl' d sq L hsq hL
        (fun g hg => hnd0 g (by simp [hg]))
      intro x hx D hD
      exact hf x (List.mem_flatMap.mpr ⟨x, hx, by simp⟩) D hD
    · -- `f` included
      have hm : flatP P d * (toOA ((chars odds).map mkOD) f).inc = flatP (P ++ [f]) (d * f.p) := by
        rw [flatP_append_one, if_pos (dvd_mul_left _ _)]
        congr 1
        apply flatP_congr
        intro g hg
        have hgo : g ∈ odds := by rw [← hP]; simp [hg]
        exact (dvd_mul_prime_iff (hO g hgo).1 hfp (hPne g hg)).symm
      have hz : zq ((chars odds).map mkOD) (resQ odds d) (toOA ((chars odds).map mkOD) f).col =
          resQ odds (d * f.p) := by
        unfold resQ toOA colOf
        exact zq_eq d f.p _ (fun o ho => by
          obtain ⟨g, -, rfl⟩ := List.mem_map.mp ho
          exact h_lt g.p)
      rw [hm, hz]
      have e : ∀ x : List ℕ, d * (f.p :: x).prod = d * f.p * x.prod := fun x => by
        simp [mul_assoc]
      simp only [e]
      apply enQ_ge hH hO htwo hnone hnd l (P ++ [f]) hP' hl' (d * f.p) _ _ (mulHi_sq hsq hfl.1)
      · exact tighten_ok (by rw [pow_add]; exact Nat.mul_lt_mul'' hL hfl.2)
      · intro g hg hgd
        have hgo : g ∈ odds := by rw [← hP]; simp [hg]
        exact hnd0 g (by simp [hg])
          ((dvd_mul_prime_iff (hO g hgo).1 hfp (hlne g hg)).mp hgd)
      · intro x hx D hD
        have := hf (f.p :: x) (List.mem_flatMap.mpr ⟨x, hx, by simp⟩) D
        rw [e] at this
        exact this hD

/-- The fast evaluator bounds the selection-free sum. -/
theorem TB_le_dsQ {hb : ℕ → ℕ → ℕ → ℕ} (hH : HB hb) {n : ℕ} {two : Option FE} {odds : List FE}
    (h : FacOK n ((two.toList ++ odds).map fun f => (f.p, f.e)))
    (hok : ∀ f ∈ two.toList ++ odds, f.t = lmTab f.p f.e)
    (htwo : ∀ f, two = some f → f.p = 2 ∧ 8 * SK * SK ≤ f.sq * f.sq)
    (hO2 : ∀ f ∈ odds, f.p ≠ 2) (hsqo : ∀ f ∈ odds, SqOK f) :
    TB n ((two.toList ++ odds).map fun f => (f.p, f.e)) ≤ dsQ hb n two odds := by
  set fs := (two.toList ++ odds).map fun f => (f.p, f.e) with hfs
  have hO : OddOK odds := fun f hf =>
    ⟨h.prime (f.p, f.e) (List.mem_map.mpr ⟨f, List.mem_append_right _ hf, rfl⟩), hO2 f hf⟩
  have hnone : two = none → n % 2 = 1 := by
    intro h0
    apply odd_of_fac h
    intro pe hpe
    simp only [hfs, h0, Option.toList_none, List.nil_append, List.mem_map] at hpe
    obtain ⟨f, hf, rfl⟩ := hpe
    exact hO2 f hf
  have hnd : (odds.map FE.p).Nodup := by
    have h1 := h.1
    simp only [hfs, List.map_map] at h1
    have h2 : ((two.toList ++ odds).map FE.p).Nodup := by
      have : (Prod.fst ∘ fun f : FE => (f.p, f.e)) = FE.p := rfl
      rw [this] at h1
      exact h1.imp (fun hab => Nat.ne_of_lt hab)
    rw [List.map_append] at h2
    exact (List.nodup_append.mp h2).2.1
  have hodd : oddPrimes fs = odds.map FE.p := by
    unfold oddPrimes
    simp only [hfs, List.map_map]
    cases two with
    | none =>
      simp only [Option.toList_none, List.nil_append]
      rw [List.filter_eq_self.mpr]
      · rfl
      · intro p hp
        simp only [List.mem_map, Function.comp_apply] at hp
        obtain ⟨f, hf, rfl⟩ := hp
        simpa using hO2 f hf
    | some t =>
      have ht2 := (htwo t rfl).1
      simp only [Option.toList_some, List.singleton_append, List.map_cons, Function.comp_apply,
        ht2, List.filter_cons, bne_self_eq_false, Bool.false_eq_true, if_false]
      rw [List.filter_eq_self.mpr]
      · rfl
      · intro p hp
        simp only [List.mem_map, Function.comp_apply] at hp
        obtain ⟨f, hf, rfl⟩ := hp
        simpa using hO2 f hf
  have hg : ∀ D, classBound D * (fs.map fun pe => lmVal pe.1 pe.2 (clsOf pe.1 D)).prod =
      classBound D * Pfull two odds D := by
    intro D
    congr 1
    unfold Pfull
    simp only [hfs, List.map_map, List.map_append, List.prod_append]
    congr 1
    · cases two with
      | none => rfl
      | some t =>
        have ht2 := (htwo t rfl).1
        simp only [Option.toList_some, List.map_cons, List.map_nil, List.prod_cons,
          List.prod_nil, mul_one, Function.comp_apply, P2]
        rw [hok t (by simp), cls2_eq, ht2, getI_lmTab (clsOf_lt 2 D)]
    · congr 1
      apply List.map_congr_left
      intro f hf
      simp only [Function.comp_apply]
      rw [hok f (by simp [hf]), getI_lmTab (clsOf_lt f.p D)]
  unfold TB
  rw [List.map_congr_left (fun D _ => hg D), discGen_eq, sqfDivs, hodd, sum_flatMap_prod]
  have hstart : (((chars odds).map mkOD).map fun _ => 1) = resQ odds 1 := by
    unfold resQ
    simp only [List.map_map]
    apply List.map_congr_left
    intro f hf
    have := (hO f (List.mem_of_mem_filter hf)).1.two_le
    simp [Function.comp_apply, mkOD_p, Nat.one_mod_eq_one.mpr (by omega : f.p ≠ 1)]
  unfold dsQ
  simp only
  rw [hstart, show (1 : ℕ) = flatP [] 1 from rfl]
  have := enQ_ge hH hO htwo hnone hnd odds [] rfl hsqo 1 SK 1 (by simp) (by norm_num)
    (fun f hf hd => by have := (hO f hf).1.two_le; have := Nat.le_of_dvd one_pos hd; omega) (by
    intro x hx D hD
    rw [one_mul] at hD
    have hmem : D ∈ discGen n fs := by
      rw [discGen_eq, sqfDivs, hodd]
      exact List.mem_flatMap.mpr ⟨x.prod, List.mem_map.mpr ⟨x, hx, rfl⟩, hD⟩
    exact ((disc_mem h D).mpr hmem).2)
  simp only [one_mul] at this
  exact this

end Paper60.FullScanWork.Q69
