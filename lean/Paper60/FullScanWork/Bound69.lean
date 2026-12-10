import Paper60.FullScanWork.Cls69
import Paper60.FullScanWork.Nrm69

/-! # A fast evaluator of the selection-free bound (Proposition 6.9)

`dsum n two odds` computes an upper bound of `Cls69.TB n fs` (the selection-free sum
`Σ_D classBound D · Π_p lmVal p e (clsOf p D)`) by enumerating the odd squarefree parts `d`
of the discriminants, carrying along
* `d`, a fixed-point upper bound `sq ≥ √d · 2^128`, a bit bound `d < 2^L`,
* the Euler residues `d^((p-1)/2) mod p` for every odd prime `p ∣ n`
  (`clsOf p D` is read off from them, `euler_cls`);
the class number is bounded by the Lemma 6.5 formula `formulaH` (`H`, `formulaH_le_H`). -/

namespace Paper60.FullScanWork.Bound69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Local69 Check69 Fast69 Disc69 Fac69 Cls69 ClassBound69 Nrm69

def SK : Nat := 2 ^ 128

/-- A prime power of the level with its local maxima `t`, `sq ≥ √r · 2^128` (`r = 8` at
`p = 2`, `r = p` otherwise) and `p < 2^lb`. -/
structure FE where
  p : Nat
  e : Nat
  t : List Nat
  sq : Nat
  lb : Nat
deriving Repr, Inhabited

/-- Semantic validity of an entry. -/
def FE.ok (f : FE) : Prop :=
  f.t = lmTab f.p f.e ∧ (if f.p = 2 then 8 else f.p) * SK * SK ≤ f.sq * f.sq ∧ f.p < 2 ^ f.lb

/-! ## Modular powers -/

def pw : Nat → Nat → Nat → Nat → Nat
  | 0, _, _, m => Nat.mod 1 m
  | k+1, b, h, m =>
    match h with
    | 0 => Nat.mod 1 m
    | h'+1 =>
      let r := pw k (Nat.mod (Nat.mul b b) m) (Nat.div (h'+1) 2) m
      cond (Nat.beq (Nat.mod (h'+1) 2) 1) (Nat.mod (Nat.mul r b) m) r

theorem pw_eq : ∀ (k b h m : ℕ), h < 2 ^ k → pw k b h m = b ^ h % m
  | 0, b, h, m, hh => by
    have : h = 0 := by simpa using hh
    subst this; simp [pw, mod_d]
  | k+1, b, h, m, hh => by
    cases h with
    | zero => simp [pw, mod_d]
    | succ h' =>
      simp only [pw, mod_d, mul_d, div_d, beq_d, cond_d]
      rw [pw_eq k _ _ _ (by rw [pow_succ] at hh; omega)]
      have hsplit : b ^ (h'+1) = (b * b) ^ ((h'+1) / 2) * b ^ ((h'+1) % 2) := by
        rw [← pow_two, ← pow_mul, ← pow_add]; congr 1; omega
      rw [hsplit, ← Nat.pow_mod]
      rcases Nat.mod_two_eq_zero_or_one (h'+1) with h2 | h2
      · rw [h2]; simp
      · rw [h2]; simp [Nat.mul_mod]

/-! ## Euler residues and classes -/

structure OD where
  p : Nat
  h : Nat
  w1 : Nat
  w4 : Nat
  w8 : Nat
  t0 : Nat
  t1 : Nat
  t2 : Nat
deriving Repr, Inhabited

def mkOD (f : FE) : OD :=
  let h := Nat.div (Nat.sub f.p 1) 2
  let w1 := pw f.p (Nat.sub f.p 1) h f.p
  { p := f.p, h := h, w1 := w1,
    w4 := Nat.mod (Nat.mul w1 (pw f.p 4 h f.p)) f.p,
    w8 := Nat.mod (Nat.mul w1 (pw f.p 8 h f.p)) f.p,
    t0 := getI f.t 0, t1 := getI f.t 1, t2 := getI f.t 2 }

def wOf (o : OD) (k : Nat) : Nat := cond (Nat.beq k 1) o.w1 (cond (Nat.beq k 4) o.w4 o.w8)

def val (o : OD) (D r w : Nat) : Nat :=
  cond (Nat.beq (Nat.mod D o.p) 0) o.t2
    (cond (Nat.beq (Nat.mod (Nat.mul r w) o.p) 1) o.t0 o.t1)

def prodO (D k : Nat) : List OD → List Nat → Nat
  | o :: os, r :: rs => Nat.mul (val o D r (wOf o k)) (prodO D k os rs)
  | _, _ => 1

def cls2 (D : Nat) : Nat :=
  cond (Nat.beq (Nat.mod D 8) 7) 0 (cond (Nat.beq (Nat.mod D 8) 3) 1
    (cond (Nat.beq (Nat.mod D 8) 4) 2 (cond (Nat.beq (Nat.mod (Nat.div D 8) 4) 1) 4 3)))

theorem cls2_eq (D : ℕ) : cls2 D = clsOf 2 D := by
  unfold cls2 clsOf
  simp only [if_true, mod_d, div_d, beq_d, cond_d, decide_eq_true_eq]

/-! ## Class-number factor -/

def mulHi (a b : Nat) : Nat := Nat.div (Nat.add (Nat.mul a b) (Nat.sub SK 1)) SK

def H (s L : Nat) : Nat :=
  Nat.add (Nat.div (Nat.mul (Nat.add (Nat.div s SK) 1) (Nat.add (Nat.mul 7 L) 20)) 30) 1

theorem SK_pos : 0 < SK := by unfold SK; positivity

theorem sqrt_le_div {D s : ℕ} (hs : D * SK * SK ≤ s * s) : (D - 1).sqrt ≤ s / SK := by
  have hK := SK_pos
  by_contra hc
  push_neg at hc
  have h1 : s / SK + 1 ≤ (D - 1).sqrt := hc
  have h2 : s < (s / SK + 1) * SK := by
    have := Nat.lt_div_mul_add (a := s) hK; nlinarith
  have h3 : (s / SK + 1) * (s / SK + 1) ≤ D - 1 :=
    le_trans (Nat.mul_le_mul h1 h1) (Nat.sqrt_le (D - 1))
  have h4 : s * s < (s / SK + 1) * SK * ((s / SK + 1) * SK) := Nat.mul_self_lt_mul_self h2
  have h5 : (s / SK + 1) * SK * ((s / SK + 1) * SK) ≤ (D - 1) * SK * SK := by
    have := Nat.mul_le_mul_right (SK * SK) h3
    nlinarith
  have h6 : (D - 1) * SK * SK ≤ D * SK * SK := by
    apply Nat.mul_le_mul_right; apply Nat.mul_le_mul_right; omega
  omega

theorem formulaH_le_H {D s L : ℕ} (hD : 0 < D) (hs : D * SK * SK ≤ s * s) (hL : D < 2 ^ L) :
    formulaH D ≤ H s L := by
  unfold formulaH H
  simp only [add_d, mul_d, div_d]
  have h1 := sqrt_le_div hs
  have h2 : D.log2 + 1 ≤ L := by
    have := (Nat.log2_lt (n := D) (by omega)).mpr hL
    omega
  apply Nat.add_le_add_right
  apply Nat.div_le_div_right
  exact Nat.mul_le_mul (by omega) (by omega)

theorem classBound_le_H {D s L : ℕ} (hf : Int.IsFundamentalDiscr (-(D:ℤ)))
    (hs : D * SK * SK ≤ s * s) (hL : D < 2 ^ L) : classBound D ≤ H s L := by
  have hD : 0 < D := Nat.pos_of_ne_zero (by rintro rfl; exact hf.ne_zero (by simp))
  exact (classBound_le_formula D hD hf).trans (formulaH_le_H hD hs hL)

/-! ## Euler residues -/

theorem neg_mod {p r : ℕ} (hr0 : 0 < r) (hrp : r < p) : (p - r) % p = ((p - 1) * r) % p := by
  have : (p - 1) * r = (p - r) + p * (r - 1) := by
    zify [show 1 ≤ p by omega, show r ≤ p by omega, show 1 ≤ r by omega]; ring
  rw [this, Nat.add_mul_mod_self_left]

theorem euler_res {p D k d : ℕ} (hp : 2 ≤ p) (hD : D = k * d) (hnd : D % p ≠ 0) (h : ℕ) :
    (p - D % p) ^ h % p = (d ^ h % p * (((p - 1) ^ h % p) * (k ^ h % p) % p)) % p := by
  have hr := Nat.mod_lt D (by omega : 0 < p)
  have key : (p - D % p) % p = ((p - 1) * D) % p := by
    rw [neg_mod (Nat.pos_of_ne_zero hnd) hr, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  rw [Nat.pow_mod, key, ← Nat.pow_mod, hD, mul_pow, mul_pow, ← Nat.mul_mod (_ ^ h) (k ^ h),
    ← Nat.mul_mod]
  congr 1
  ring

/-! ## The enumeration -/

def colOf (ods : List OD) (g : FE) : List Nat := ods.map fun o => pw o.p g.p o.h o.p

def P2 (two : Option FE) (D : Nat) : Nat :=
  match two with
  | none => 1
  | some f => getI f.t (cls2 D)

def term (two : Option FE) (D k s L : Nat) (ods : List OD) (rs : List Nat) : Nat :=
  Nat.mul (H s L) (Nat.mul (P2 two D) (prodO D k ods rs))

def leaf (n : Nat) (two : Option FE) (ods : List OD) (d sq L : Nat) (rs : List Nat) : Nat :=
  Nat.add (cond (Nat.beq (Nat.mod d 4) 3) (term two d 1 sq L ods rs) 0)
    (Nat.add (cond (Nat.beq (Nat.mod d 4) 1 && Nat.beq (Nat.mod n 4) 0)
        (term two (Nat.mul 4 d) 4 (Nat.mul 2 sq) (Nat.add L 2) ods rs) 0)
      (cond (Nat.beq (Nat.mod n 8) 0)
        (match two with
         | none => 0
         | some f => term two (Nat.mul 8 d) 8 (mulHi sq f.sq) (Nat.add L 3) ods rs) 0))

def tighten (D L : Nat) : Nat := cond (Nat.blt D (Nat.pow 2 (Nat.sub L 1))) (Nat.sub L 1) L

def zmul : List Nat → List Nat → List OD → List Nat
  | r :: rs, c :: cs, o :: os => Nat.mod (Nat.mul r c) o.p :: zmul rs cs os
  | _, _, _ => []

def enum (n : Nat) (two : Option FE) (ods : List OD) :
    List FE → List (List Nat) → Nat → Nat → Nat → List Nat → Nat
  | [], _, d, sq, L, rs => leaf n two ods d sq L rs
  | f :: fs, c :: cs, d, sq, L, rs =>
    Nat.add (enum n two ods fs cs d sq L rs)
      (enum n two ods fs cs (Nat.mul d f.p) (mulHi sq f.sq) (tighten (Nat.mul d f.p) (Nat.add L f.lb))
        (zmul rs c ods))
  | _ :: _, [], _, _, _, _ => 0

/-- The fast upper bound of `TB`. -/
def dsum (n : Nat) (two : Option FE) (odds : List FE) : Nat :=
  let ods := odds.map mkOD
  enum n two ods odds (odds.map (colOf ods)) 1 SK 1 (ods.map fun _ => 1)

/-! ## Soundness of the enumeration -/

def variants (n d : ℕ) : List ℕ :=
  (if d % 4 = 3 then [d] else []) ++ (if d % 4 = 1 ∧ n % 4 = 0 then [4*d] else []) ++
    (if n % 8 = 0 then [8*d] else [])

theorem discGen_eq (n : ℕ) (fs : List (ℕ × ℕ)) :
    discGen n fs = (sqfDivs fs).flatMap (variants n) := rfl

def Pfull (two : Option FE) (odds : List FE) (D : ℕ) : ℕ :=
  P2 two D * (odds.map fun f => getI f.t (clsOf f.p D)).prod

def Phi (n : ℕ) (two : Option FE) (odds : List FE) (d : ℕ) : ℕ :=
  ((variants n d).map fun D => classBound D * Pfull two odds D).sum

/-- Odd entries are odd primes. -/
def OddOK (odds : List FE) : Prop := ∀ f ∈ odds, f.p.Prime ∧ f.p ≠ 2

theorem mkOD_p (f : FE) : (mkOD f).p = f.p := rfl
theorem mkOD_h (f : FE) : (mkOD f).h = (f.p - 1) / 2 := rfl

theorem h_lt (p : ℕ) : (p - 1) / 2 < 2 ^ p :=
  lt_of_le_of_lt (Nat.div_le_self _ _) (lt_of_le_of_lt (Nat.sub_le p 1) Nat.lt_two_pow_self)

theorem val_eq {f : FE} (hp : f.p.Prime) (hp2 : f.p ≠ 2) {k d D : ℕ} (hk : k = 1 ∨ k = 4 ∨ k = 8)
    (hD : D = k * d) :
    val (mkOD f) D (d ^ ((f.p - 1) / 2) % f.p) (wOf (mkOD f) k) = getI f.t (clsOf f.p D) := by
  have h2 := hp.two_le
  have hh := h_lt f.p
  unfold val clsOf
  simp only [mkOD, if_neg hp2, mod_d, mul_d, beq_d, cond_d, decide_eq_true_eq, sub_d, div_d]
  by_cases hD0 : D % f.p = 0
  · simp [hD0]
  · simp only [hD0, if_false, powMod_eq]
    rw [euler_res h2 hD hD0]
    have e1 : pw f.p (f.p - 1) ((f.p - 1) / 2) f.p = (f.p - 1) ^ ((f.p - 1) / 2) % f.p :=
      pw_eq _ _ _ _ hh
    have e4 : pw f.p 4 ((f.p - 1) / 2) f.p = 4 ^ ((f.p - 1) / 2) % f.p := pw_eq _ _ _ _ hh
    have e8 : pw f.p 8 ((f.p - 1) / 2) f.p = 8 ^ ((f.p - 1) / 2) % f.p := pw_eq _ _ _ _ hh
    unfold wOf
    simp only [beq_d, cond_d, decide_eq_true_eq, mod_d, mul_d]
    rcases hk with rfl | rfl | rfl
    · simp only [if_true, e1, one_pow, Nat.one_mod_eq_one.mpr (by omega : f.p ≠ 1), mul_one,
        Nat.mod_mod]
      split_ifs <;> rfl
    · simp only [show (4:ℕ) ≠ 1 by norm_num, if_false, if_true, e1, e4]
      split_ifs <;> rfl
    · simp only [show (8:ℕ) ≠ 1 by norm_num, show (8:ℕ) ≠ 4 by norm_num, if_false, e1, e8]
      split_ifs <;> rfl

theorem prodO_eq {d k D : ℕ} (hk : k = 1 ∨ k = 4 ∨ k = 8) (hD : D = k * d) :
    ∀ odds : List FE, OddOK odds →
      prodO D k (odds.map mkOD) ((odds.map mkOD).map fun o => d ^ o.h % o.p) =
        (odds.map fun f => getI f.t (clsOf f.p D)).prod
  | [], _ => rfl
  | f :: odds, hO => by
    have hf := hO f (by simp)
    simp only [List.map_cons, prodO, List.prod_cons, mul_d]
    rw [prodO_eq hk hD odds (fun g hg => hO g (by simp [hg]))]
    congr 1
    exact val_eq hf.1 hf.2 hk hD

theorem ceil_mul (a K : ℕ) (hK : 0 < K) : a ≤ (a + (K - 1)) / K * K := by
  have h1 := Nat.div_add_mod (a + (K - 1)) K
  have h2 := Nat.mod_lt (a + (K - 1)) hK
  rw [Nat.mul_comm] at h1
  omega

theorem mulHi_sq {d p sq s : ℕ} (h1 : d * SK * SK ≤ sq * sq) (h2 : p * SK * SK ≤ s * s) :
    (d * p) * SK * SK ≤ mulHi sq s * mulHi sq s := by
  have hK := SK_pos
  have hm : sq * s ≤ mulHi sq s * SK := by
    unfold mulHi; simp only [add_d, mul_d, sub_d, div_d]; exact ceil_mul _ _ hK
  have h3 : (d * SK * SK) * (p * SK * SK) ≤ (sq * sq) * (s * s) := Nat.mul_le_mul h1 h2
  have h4 : (sq * s) * (sq * s) ≤ (mulHi sq s * SK) * (mulHi sq s * SK) := Nat.mul_le_mul hm hm
  have h5 : (d * p * SK * SK) * (SK * SK) ≤ (mulHi sq s * mulHi sq s) * (SK * SK) := by
    calc (d * p * SK * SK) * (SK * SK) = (d * SK * SK) * (p * SK * SK) := by ring
      _ ≤ (sq * sq) * (s * s) := h3
      _ = (sq * s) * (sq * s) := by ring
      _ ≤ (mulHi sq s * SK) * (mulHi sq s * SK) := h4
      _ = (mulHi sq s * mulHi sq s) * (SK * SK) := by ring
  exact Nat.le_of_mul_le_mul_right h5 (by positivity)

theorem tighten_ok {D L : ℕ} (h : D < 2 ^ L) : D < 2 ^ tighten D L := by
  unfold tighten
  simp only [blt_d, pow_d, sub_d, cond_d, decide_eq_true_eq]
  split_ifs with h' <;> assumption

theorem zmul_eq (d f : ℕ) : ∀ odds : List FE,
    zmul ((odds.map mkOD).map fun o => d ^ o.h % o.p) (colOf (odds.map mkOD) ⟨f, 0, [], 0, 0⟩ |>.map id)
      (odds.map mkOD) = (odds.map mkOD).map fun o => (d * f) ^ o.h % o.p
  | [] => rfl
  | g :: odds => by
    simp only [List.map_cons, colOf, List.map_id] at *
    simp only [zmul, mod_d, mul_d]
    have ih := zmul_eq d f odds
    simp only [colOf, List.map_id] at ih
    rw [ih, show pw (mkOD g).p f (mkOD g).h (mkOD g).p = f ^ (mkOD g).h % (mkOD g).p from
      pw_eq _ _ _ _ (h_lt g.p)]
    simp only [id, List.cons.injEq, and_true]
    rw [← Nat.mul_mod, mul_pow]

theorem colOf_p (ods : List OD) (g : FE) : colOf ods g = colOf ods ⟨g.p, 0, [], 0, 0⟩ := rfl

theorem sum_ite_single {g : ℕ → ℕ} {c : Prop} [Decidable c] {x : ℕ} :
    ((if c then [x] else []).map g).sum = if c then g x else 0 := by
  split_ifs <;> simp

theorem term_ge {two : Option FE} {odds : List FE} (hO : OddOK odds) {k d D s L : ℕ}
    (hk : k = 1 ∨ k = 4 ∨ k = 8) (hD : D = k * d) (hf : Int.IsFundamentalDiscr (-(D:ℤ)))
    (hs : D * SK * SK ≤ s * s) (hL : D < 2 ^ L) :
    classBound D * Pfull two odds D ≤
      term two D k s L (odds.map mkOD) ((odds.map mkOD).map fun o => d ^ o.h % o.p) := by
  unfold term Pfull
  simp only [mul_d]
  rw [prodO_eq hk hD odds hO]
  exact Nat.mul_le_mul_right _ (classBound_le_H hf hs hL)

theorem leaf_ge {n : ℕ} {two : Option FE} {odds : List FE} (hO : OddOK odds)
    (htwo : ∀ f, two = some f → f.p = 2 ∧ 8 * SK * SK ≤ f.sq * f.sq)
    (hnone : two = none → n % 2 = 1)
    {d sq L : ℕ} (hsq : d * SK * SK ≤ sq * sq) (hL : d < 2 ^ L)
    (hfund : ∀ D ∈ variants n d, Int.IsFundamentalDiscr (-(D:ℤ))) :
    Phi n two odds d ≤ leaf n two (odds.map mkOD) d sq L ((odds.map mkOD).map fun o => d ^ o.h % o.p) := by
  have hv1 : d % 4 = 3 → Int.IsFundamentalDiscr (-(d:ℤ)) := fun h =>
    hfund d (by simp [variants, h])
  have hv4 : d % 4 = 1 ∧ n % 4 = 0 → Int.IsFundamentalDiscr (-((4*d : ℕ):ℤ)) := fun h =>
    hfund (4*d) (by simp [variants, h])
  have hv8 : n % 8 = 0 → Int.IsFundamentalDiscr (-((8*d : ℕ):ℤ)) := fun h =>
    hfund (8*d) (by simp [variants, h])
  unfold Phi variants leaf
  simp only [List.map_append, List.sum_append, sum_ite_single, add_d, mul_d, mod_d, beq_d,
    cond_d, decide_eq_true_eq, Bool.and_eq_true]
  refine le_trans ?_ (le_of_eq (Nat.add_assoc _ _ _))
  refine Nat.add_le_add (Nat.add_le_add ?_ ?_) ?_
  · split_ifs with h
    · exact term_ge hO (Or.inl rfl) (by ring) (hv1 h) hsq hL
    · exact le_rfl
  · split_ifs with h
    · refine term_ge hO (Or.inr (Or.inl rfl)) rfl (hv4 h) ?_ ?_
      · nlinarith
      · rw [pow_add]; omega
    · exact le_rfl
  · split_ifs with h
    · cases two with
      | none => have := hnone rfl; omega
      | some f =>
        obtain ⟨-, hf8⟩ := htwo f rfl
        refine term_ge hO (Or.inr (Or.inr rfl)) rfl (hv8 h) ?_ ?_
        · have := mulHi_sq hsq hf8; rw [show 8 * d = d * 8 by ring]; exact this
        · rw [pow_add]; omega
    · exact le_rfl

theorem sum_flatMap_pair (g : List ℕ → ℕ) (a : ℕ) : ∀ L : List (List ℕ),
    ((L.flatMap fun x => [x, a :: x]).map g).sum = (L.map g).sum + (L.map fun x => g (a :: x)).sum
  | [] => rfl
  | x :: L => by
    simp only [List.flatMap_cons, List.map_append, List.sum_append, sum_flatMap_pair g a L,
      List.map_cons, List.sum_cons, List.map_nil, List.sum_nil]
    ring

/-- Validity of the square-root and bit bounds of an odd entry. -/
def SqOK (f : FE) : Prop := f.p * SK * SK ≤ f.sq * f.sq ∧ f.p < 2 ^ f.lb

theorem enum_ge {n : ℕ} {two : Option FE} {odds : List FE} (hO : OddOK odds)
    (htwo : ∀ f, two = some f → f.p = 2 ∧ 8 * SK * SK ≤ f.sq * f.sq)
    (hnone : two = none → n % 2 = 1) :
    ∀ (l : List FE), (∀ f ∈ l, SqOK f) → ∀ (d sq L : ℕ), d * SK * SK ≤ sq * sq → d < 2 ^ L →
      (∀ x ∈ (l.map FE.p).sublists, ∀ D ∈ variants n (d * x.prod),
        Int.IsFundamentalDiscr (-(D:ℤ))) →
      ((l.map FE.p).sublists.map fun x => Phi n two odds (d * x.prod)).sum ≤
        enum n two (odds.map mkOD) l (l.map (colOf (odds.map mkOD))) d sq L
          ((odds.map mkOD).map fun o => d ^ o.h % o.p)
  | [], _, d, sq, L, hsq, hL, hf => by
    simp only [List.map_nil, List.sublists_nil, List.map_cons, List.prod_nil, mul_one,
      List.sum_cons, List.sum_nil, add_zero, enum]
    exact leaf_ge hO htwo hnone hsq hL (by simpa using hf [] (by simp))
  | f :: l, hl, d, sq, L, hsq, hL, hf => by
    have hfl := hl f (by simp)
    have hl' : ∀ g ∈ l, SqOK g := fun g hg => hl g (by simp [hg])
    simp only [List.map_cons, List.sublists_cons, List.bind_eq_flatMap] at hf ⊢
    rw [sum_flatMap_pair]
    simp only [enum, add_d]
    apply Nat.add_le_add
    · apply enum_ge hO htwo hnone l hl' d sq L hsq hL
      intro x hx D hD
      exact hf x (List.mem_flatMap.mpr ⟨x, hx, by simp⟩) D hD
    · have hz := zmul_eq d f.p odds
      rw [colOf_p (odds.map mkOD) f, mul_d]
      simp only [List.map_id] at hz
      rw [hz]
      have e : ∀ x : List ℕ, d * (f.p :: x).prod = d * f.p * x.prod := fun x => by
        simp [mul_assoc]
      simp only [e]
      apply enum_ge hO htwo hnone l hl' (d * f.p) _ _ (mulHi_sq hsq hfl.1)
      · exact tighten_ok (by rw [pow_add]; exact Nat.mul_lt_mul'' hL hfl.2)
      · intro x hx D hD
        have := hf (f.p :: x) (List.mem_flatMap.mpr ⟨x, hx, by simp⟩) D
        rw [e] at this
        exact this hD

theorem getI_eq : ∀ (l : List ℕ) (i : ℕ), getI l i = l.getD i 0
  | [], _ => rfl
  | a :: l, 0 => rfl
  | a :: l, i+1 => by simp [getI, getI_eq l i]

theorem getI_lmTab {p e cls : ℕ} (h : cls < nCls p) : getI (lmTab p e) cls = lmVal p e cls := by
  rw [getI_eq, lmTab, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range h]
  rfl

theorem clsOf_lt (p D : ℕ) : clsOf p D < nCls p := by
  unfold clsOf nCls
  split_ifs <;> omega

theorem sum_flatMap_prod (L : List (List ℕ)) (V : ℕ → List ℕ) (g : ℕ → ℕ) :
    (((L.map List.prod).flatMap V).map g).sum = (L.map fun x => ((V x.prod).map g).sum).sum := by
  induction L with
  | nil => rfl
  | cons x L ih => simp [List.flatMap_cons, ih]

theorem odd_of_fac {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (h2 : ∀ pe ∈ fs, pe.1 ≠ 2) :
    n % 2 = 1 := by
  by_contra hc
  have hd : 2 ∣ n := by omega
  have hmem : 2 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_two, hd, h.pos.ne'⟩
  rw [h.primeFactors] at hmem
  simp only [List.mem_toFinset, List.mem_map] at hmem
  obtain ⟨pe, hpe, he⟩ := hmem
  exact h2 pe hpe he

/-- The fast evaluator bounds the selection-free sum. -/
theorem TB_le_dsum {n : ℕ} {two : Option FE} {odds : List FE}
    (h : FacOK n ((two.toList ++ odds).map fun f => (f.p, f.e)))
    (hok : ∀ f ∈ two.toList ++ odds, f.t = lmTab f.p f.e)
    (htwo : ∀ f, two = some f → f.p = 2 ∧ 8 * SK * SK ≤ f.sq * f.sq)
    (hO2 : ∀ f ∈ odds, f.p ≠ 2) (hsqo : ∀ f ∈ odds, SqOK f) :
    TB n ((two.toList ++ odds).map fun f => (f.p, f.e)) ≤ dsum n two odds := by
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
  have hstart : ((odds.map mkOD).map fun _ => 1) = (odds.map mkOD).map fun o => 1 ^ o.h % o.p := by
    simp only [List.map_map]
    apply List.map_congr_left
    intro f hf
    have := (hO f hf).1.two_le
    simp [Function.comp_apply, mkOD_p, Nat.one_mod_eq_one.mpr (by omega : f.p ≠ 1)]
  unfold dsum
  simp only
  rw [hstart]
  have := enum_ge hO htwo hnone odds hsqo 1 SK 1 (by simp) (by norm_num) (by
    intro x hx D hD
    rw [one_mul] at hD
    have hmem : D ∈ discGen n fs := by
      rw [discGen_eq, sqfDivs, hodd]
      exact List.mem_flatMap.mpr ⟨x.prod, List.mem_map.mpr ⟨x, hx, rfl⟩, hD⟩
    exact ((disc_mem h D).mpr hmem).2)
  simp only [one_mul] at this
  exact this

end Paper60.FullScanWork.Bound69
