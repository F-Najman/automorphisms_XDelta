import Paper60.FullScanWork.Q69

/-! # The member check of the Proposition 6.9 scan

`memOK SL n two odds` certifies `Good n := 500 < n → n ∉ exactLevels → ¬ flagged n` from a
factorization `two.toList ++ odds` of `n` with local tables (`EntOK`):
* the selection-free bound `dsQ hbF` (Lemma 6.5 class numbers) against the exact threshold
  (`thrOK`), or
* `n ≤ 500`, or `n ∈ exactLevels`, or `n` in a list `SL` of separately certified levels. -/

namespace Paper60.FullScanWork.Mem69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Local69 Check69 Fast69 Disc69 Fac69 Cls69 ClassBound69 Nrm69 Bound69 Q69

set_option linter.deprecated false

def psiE (f : FE) : Nat := Nat.mul (Nat.pow f.p (Nat.sub f.e 1)) (Nat.add f.p 1)
def nu2E (f : FE) : Nat := cond (Nat.beq f.p 2) 1 (cond (Nat.beq (Nat.mod f.p 4) 1) 2 0)
def nu3E (f : FE) : Nat := cond (Nat.beq f.p 3) 1 (cond (Nat.beq (Nat.mod f.p 3) 1) 2 0)
def cuE (f : FE) : Nat := Defs.cuspsF f.p f.e

def prodE (g : FE → Nat) (l : List FE) : Nat :=
  List.rec (motive := fun _ => Nat) 1 (fun f _ ih => Nat.mul (g f) ih) l

/-- `24 B < threshold12 n`, evaluated from the factorization. -/
def thrOK (n B : Nat) (all : List FE) : Bool :=
  Nat.blt
    (Nat.add (Nat.add (Nat.add (Nat.mul 24 B)
      (Nat.mul 3 (cond (Nat.beq (Nat.mod n 4) 0) 0 (prodE nu2E all))))
      (Nat.mul 4 (cond (Nat.beq (Nat.mod n 9) 0) 0 (prodE nu3E all))))
      (Nat.mul 6 (prodE cuE all)))
    (prodE psiE all)

theorem prodE_eq (g : FE → ℕ) : ∀ l : List FE, prodE g l = (l.map g).prod
  | [] => rfl
  | f :: l => by
    show g f * prodE g l = _
    rw [prodE_eq g l]; simp

theorem thrOK_sound {n B : ℕ} {all : List FE} (h : thrOK n B all = true) :
    24 * (B : ℤ) < thrF n (all.map fun f => (f.p, f.e)) := by
  unfold thrOK at h
  simp only [add_d, mul_d, mod_d, beq_d, cond_d, decide_eq_true_eq, blt_d] at h
  simp only [prodE_eq] at h
  unfold thrF
  simp only [List.map_map]
  have e1 : (all.map ((fun pe : ℕ × ℕ => pe.1 ^ (pe.2 - 1) * (pe.1 + 1)) ∘ fun f => (f.p, f.e))) =
      all.map psiE := by
    apply List.map_congr_left; intro f _; simp [psiE, pow_d, sub_d, add_d, mul_d]
  have e2 : (all.map ((fun pe : ℕ × ℕ => if pe.1 = 2 then 1 else if pe.1 % 4 = 1 then 2 else 0) ∘
      fun f => (f.p, f.e))) = all.map nu2E := by
    apply List.map_congr_left; intro f _
    simp only [Function.comp_apply, nu2E, beq_d, mod_d, cond_d, decide_eq_true_eq]
  have e3 : (all.map ((fun pe : ℕ × ℕ => if pe.1 = 3 then 1 else if pe.1 % 3 = 1 then 2 else 0) ∘
      fun f => (f.p, f.e))) = all.map nu3E := by
    apply List.map_congr_left; intro f _
    simp only [Function.comp_apply, nu3E, beq_d, mod_d, cond_d, decide_eq_true_eq]
  have e4 : (all.map ((fun pe : ℕ × ℕ => Defs.cuspsF pe.1 pe.2) ∘ fun f => (f.p, f.e))) =
      all.map cuE := by
    apply List.map_congr_left; intro f _; rfl
  rw [e1, e2, e3, e4]
  generalize (all.map psiE).prod = P at h ⊢
  generalize (all.map nu2E).prod = A at h ⊢
  generalize (all.map nu3E).prod = C at h ⊢
  generalize (all.map cuE).prod = U at h ⊢
  split_ifs at h ⊢ <;> omega

/-- Validity of a factorization with local data. -/
structure EntOK (n : ℕ) (two : Option FE) (odds : List FE) : Prop where
  fac : FacOK n ((two.toList ++ odds).map fun f => (f.p, f.e))
  tab : ∀ f ∈ two.toList ++ odds, f.t = lmTab f.p f.e
  two : ∀ f, two = some f → f.p = 2 ∧ 8 * SK * SK ≤ f.sq * f.sq
  odd : ∀ f ∈ odds, f.p ≠ 2
  sq : ∀ f ∈ odds, SqOK f

def memFast (n : Nat) (two : Option FE) (odds : List FE) : Bool :=
  thrOK n (dsQ hbF n two odds) (two.toList ++ odds)

theorem memFast_sound {n : ℕ} {two : Option FE} {odds : List FE} (hE : EntOK n two odds)
    (hn : 2 ≤ n) (h : memFast n two odds = true) : ¬ flagged n :=
  not_flagged_of_TB hE.fac hn (TB_le_dsQ hbF_ok hE.fac hE.tab hE.two hE.odd hE.sq)
    (thrOK_sound h)

/-! ## Exact class numbers from a search tree -/

inductive CT where
  | lf : CT
  | nd (D h : Nat) (l r : CT) : CT
deriving Repr, Inhabited

def lookImpl : CT → Nat → Nat
  | .lf, _ => 0
  | .nd D' h l r, D => cond (Nat.blt D D') (lookImpl l D) (cond (Nat.blt D' D) (lookImpl r D) h)

/-- Lookup (`0` if absent); the recursor form is cheap for the kernel. -/
@[implemented_by lookImpl]
def look (T : CT) (D : Nat) : Nat :=
  CT.rec (motive := fun _ => Nat) 0
    (fun D' h _ _ il ir => cond (Nat.blt D D') il (cond (Nat.blt D' D) ir h)) T

def CT.pairs : CT → List (Nat × Nat)
  | lf => []
  | nd D h l r => (D, h) :: (l.pairs ++ r.pairs)

theorem look_mem : ∀ (T : CT) (D : ℕ), look T D ≠ 0 → (D, look T D) ∈ T.pairs
  | .lf, D, h => by simp [look] at h
  | .nd D' h' l r, D, hne => by
    have hl := look_mem l D
    have hr := look_mem r D
    have e : look (.nd D' h' l r) D = cond (Nat.blt D D') (look l D) (cond (Nat.blt D' D) (look r D) h') :=
      rfl
    rw [e] at hne ⊢
    simp only [blt_d, cond_d, decide_eq_true_eq] at hne ⊢
    simp only [CT.pairs, List.mem_cons, List.mem_append]
    split_ifs at hne ⊢ with h1 h2
    · exact Or.inr (Or.inl (hl hne))
    · exact Or.inr (Or.inr (hr hne))
    · left; congr; omega

/-- All pairs of the tree are exact class numbers. -/
def CTOK (T : CT) : Prop := ∀ p ∈ T.pairs, classBound p.1 = p.2

def hbT (T : CT) (D s L : Nat) : Nat :=
  cond (Nat.beq (look T D) 0) (H s L) (look T D)

theorem hbT_ok {T : CT} (hT : CTOK T) : HB (hbT T) := by
  intro D s L hf hs hL
  unfold hbT
  simp only [beq_d, cond_d, decide_eq_true_eq]
  split_ifs with h
  · exact classBound_le_H hf hs hL
  · exact le_of_eq (hT _ (look_mem T D h))

def memTab (T : CT) (n : Nat) (two : Option FE) (odds : List FE) : Bool :=
  thrOK n (dsQ (hbT T) n two odds) (two.toList ++ odds)

theorem memTab_sound {T : CT} (hT : CTOK T) {n : ℕ} {two : Option FE} {odds : List FE}
    (hE : EntOK n two odds) (hn : 2 ≤ n) (h : memTab T n two odds = true) : ¬ flagged n :=
  not_flagged_of_TB hE.fac hn (TB_le_dsQ (hbT_ok hT) hE.fac hE.tab hE.two hE.odd hE.sq)
    (thrOK_sound h)

/-- The property certified for every candidate. -/
def Good (n : ℕ) : Prop := 500 < n → n ∉ Levels.exactLevels → ¬ flagged n

def memOK (T : CT) (SL : List Nat) (n : Nat) (two : Option FE) (odds : List FE) : Bool :=
  memFast n two odds || Nat.ble n 500 || Levels.exactLevels.contains n || memTab T n two odds ||
    SL.contains n

theorem memOK_sound {T : CT} (hT : CTOK T) {SL : List ℕ} (hSL : ∀ m ∈ SL, Good m) {n : ℕ}
    {two : Option FE} {odds : List FE} (hE : EntOK n two odds) (h : memOK T SL n two odds = true) :
    Good n := by
  intro h500 hlev
  unfold memOK at h
  simp only [Bool.or_eq_true, ble_d, decide_eq_true_eq, List.contains_iff_mem] at h
  rcases h with (((h | h) | h) | h) | h
  · exact memFast_sound hE (by omega) h
  · omega
  · exact absurd h hlev
  · exact memTab_sound hT hE (by omega) h
  · exact hSL n h h500 hlev

end Paper60.FullScanWork.Mem69
