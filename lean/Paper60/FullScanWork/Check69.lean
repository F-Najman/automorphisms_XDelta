import Paper60.FullScanWork.Disc69
import Paper60.FullScanWork.Local69
import Paper60.FullScanWork.Class69
import Paper60.FullScanWork.DefsSpec

/-! # A sound, kernel-evaluable checker for `flagged` (Proposition 6.9)

Given a factorization certificate `fs` of `n` and a class-number function `hcl` on the
generated discriminants,

* `thr_eq`     : `threshold12 n = thrF n fs`;
* `evenSel_iff`: `evenSelection n c` iff the codes `c p` are local types and the parity
  search `evenP` succeeds (C: `parmask`/`combine`);
* `score_eq`   : `score n c = scoreF n fs hcl cs` if `hcl = classBound` on `discGen n fs`,
  `score_le`   : `score n c ≤ scoreUB n fs hcl cs` if `classBound ≤ hcl` there;
* `not_flagged`: `negCheck n fs hcl = true → ¬ flagged n` (exhaustive over all selections,
  i.e. all lists of local type codes, with the signed unit correction);
* `flagged_of` : `posCheck n fs hcl cs = true → flagged n` for an explicit selection. -/

namespace Paper60.FullScanWork.Check69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Fac69
open Paper60.FullScanWork.Disc69 Paper60.FullScanWork.Local69

instance (p e c : ℕ) : Decidable (localType p e c) := by unfold localType; infer_instance
instance (p c : ℕ) (b : Bool) : Decidable (parityAllowed p c b) := by
  unfold parityAllowed; infer_instance

theorem localType_lt {p e c : ℕ} (h : localType p e c) : c < 2 * e + 2 := by
  unfold localType at h
  split_ifs at h
  · simp [twoTypes] at h
    rcases h with h | h | ⟨a, ha, h⟩ <;> omega
  · simp [oddTypes] at h
    rcases h with h | h | h | ⟨a, ha, h⟩ <;> omega

/-! ## Parity -/

def evenG (A : ℕ → Bool → Bool) : List ℕ → Bool → Bool
  | [], t => !t
  | p :: L, t => (A p false && evenG A L t) || (A p true && evenG A L (!t))

theorem evenG_iff (A : ℕ → Bool → Bool) : ∀ (L : List ℕ), L.Nodup → ∀ t : Bool,
    (∃ b : ℕ → Bool, (∀ p ∈ L, A p (b p) = true) ∧
      (L.map fun p => (b p).toNat).sum % 2 = t.toNat) ↔ evenG A L t = true
  | [], _, t => by cases t <;> simp [evenG]
  | p :: L, hL, t => by
    rw [List.nodup_cons] at hL
    have ih := evenG_iff A L hL.2
    simp only [evenG, Bool.or_eq_true, Bool.and_eq_true, List.mem_cons, forall_eq_or_imp,
      List.map_cons, List.sum_cons]
    constructor
    · rintro ⟨b, ⟨hp, hA⟩, hs⟩
      cases hbp : b p
      · left
        rw [hbp] at hp hs
        exact ⟨hp, (ih t).mp ⟨b, hA, by simpa using hs⟩⟩
      · right
        rw [hbp] at hp hs
        refine ⟨hp, (ih (!t)).mp ⟨b, hA, ?_⟩⟩
        cases t <;> simp at hs ⊢ <;> omega
    · have key : ∀ (x : Bool) (b' : ℕ → Bool), (∀ q ∈ L, A q (b' q) = true) →
          ∀ q ∈ L, Function.update b' p x q = b' q := fun x b' _ q hq =>
        Function.update_of_ne (fun h : q = p => hL.1 (h ▸ hq)) _ _
      rintro (⟨hp, hr⟩ | ⟨hp, hr⟩)
      · obtain ⟨b', hA, hs⟩ := (ih t).mpr hr
        refine ⟨Function.update b' p false, ⟨by simpa using hp, fun q hq => ?_⟩, ?_⟩
        · rw [key false b' hA q hq]; exact hA q hq
        · rw [List.map_congr_left (fun q hq => by rw [key false b' hA q hq])]
          simpa using hs
      · obtain ⟨b', hA, hs⟩ := (ih (!t)).mpr hr
        refine ⟨Function.update b' p true, ⟨by simpa using hp, fun q hq => ?_⟩, ?_⟩
        · rw [key true b' hA q hq]; exact hA q hq
        · rw [List.map_congr_left (fun q hq => by rw [key true b' hA q hq])]
          simp only [Function.update_self, Bool.toNat_true]
          cases t <;> simp at hs ⊢ <;> omega

/-- Parity search over `(p, code)` pairs. -/
def evenP : List (ℕ × ℕ) → Bool → Bool
  | [], t => !t
  | (p, c) :: L, t => (decide (parityAllowed p c false) && evenP L t) ||
      (decide (parityAllowed p c true) && evenP L (!t))

theorem evenP_map (c : ℕ → ℕ) : ∀ (L : List ℕ) (t : Bool),
    evenP (L.map fun p => (p, c p)) t =
      evenG (fun p x => decide (parityAllowed p (c p) x)) L t
  | [], t => rfl
  | p :: L, t => by simp only [List.map_cons, evenP, evenG, evenP_map c L]

/-! ## Selections -/

def codes (p e : ℕ) : List ℕ := (List.range (2*e+2)).filter fun c => decide (localType p e c)

def prodL : List (List ℕ) → List (List ℕ)
  | [] => [[]]
  | l :: ls => l.flatMap fun x => (prodL ls).map (x :: ·)

def allSels (fs : List (ℕ × ℕ)) : List (List ℕ) := prodL (fs.map fun pe => codes pe.1 pe.2)

theorem map_mem_allSels (g : ℕ × ℕ → ℕ) : ∀ fs : List (ℕ × ℕ),
    (∀ pe ∈ fs, localType pe.1 pe.2 (g pe)) → fs.map g ∈ allSels fs
  | [], _ => by simp [allSels, prodL]
  | pe :: fs, h => by
    simp only [List.mem_cons, forall_eq_or_imp] at h
    have ih := map_mem_allSels g fs h.2
    simp only [allSels, List.map_cons, prodL, List.mem_flatMap, List.mem_map] at ih ⊢
    refine ⟨g pe, ?_, _, ih, rfl⟩
    simp only [codes, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact ⟨localType_lt h.1, h.1⟩

def typesOK (fs : List (ℕ × ℕ)) (cs : List ℕ) : Bool :=
  (List.zipWith (fun pe c => decide (localType pe.1 pe.2 c)) fs cs).all id

def selEven (fs : List (ℕ × ℕ)) (cs : List ℕ) : Bool :=
  evenP (List.zipWith (fun pe c => (pe.1, c)) fs cs) false

theorem zipWith_map_self {α β γ : Type*} (f : α → β → γ) (g : α → β) :
    ∀ l : List α, List.zipWith f l (l.map g) = l.map fun a => f a (g a)
  | [] => rfl
  | a :: l => by simp [zipWith_map_self f g l]

theorem evenSel_iff {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (c : ℕ → ℕ) :
    evenSelection n c ↔ typesOK fs (fs.map fun pe => c pe.1) = true ∧
      selEven fs (fs.map fun pe => c pe.1) = true := by
  unfold evenSelection typesOK selEven
  rw [zipWith_map_self, zipWith_map_self]
  have e1 := fac_forall h (fun p e => localType p e (c p))
  rw [e1, h.primeFactors]
  simp only [List.all_eq_true, List.mem_map, id, decide_eq_true_eq, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  apply and_congr Iff.rfl
  have e2 : (fs.map fun pe => (pe.1, c pe.1)) = (fs.map Prod.fst).map fun p => (p, c p) := by
    simp
  rw [e2, evenP_map, ← evenG_iff _ _ h.nodup false]
  simp only [List.mem_toFinset, decide_eq_true_eq, Bool.toNat_false]
  apply exists_congr; intro b
  rw [List.sum_toFinset _ h.nodup]

/-! ## Score -/

def xF (fs : List (ℕ × ℕ)) (D : ℕ) (cs : List ℕ) : ℤ :=
  (List.zipWith (fun pe c => lwF pe.1 pe.2 D c false) fs cs).prod -
    (if D > 4 then (List.zipWith (fun pe c => lwF pe.1 pe.2 D c true) fs cs).prod else 0)

def scoreF (n : ℕ) (fs : List (ℕ × ℕ)) (hcl : ℕ → ℕ) (cs : List ℕ) : ℤ :=
  ((discGen n fs).map fun D => (hcl D : ℤ) * xF fs D cs).sum

def scoreUB (n : ℕ) (fs : List (ℕ × ℕ)) (hcl : ℕ → ℕ) (cs : List ℕ) : ℤ :=
  ((discGen n fs).map fun D => (hcl D : ℤ) * max (xF fs D cs) 0).sum

theorem score_eq0 {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hnd : (discGen n fs).Nodup)
    (c : ℕ → ℕ) :
    score n c = ((discGen n fs).map fun D =>
      (classBound D : ℤ) * xF fs D (fs.map fun pe => c pe.1)).sum := by
  unfold score
  rw [filter_eq h, List.sum_toFinset _ hnd]
  congr 1
  apply List.map_congr_left
  intro D _
  unfold xF
  rw [zipWith_map_self, zipWith_map_self,
    fac_prod h (fun p e => localWeighted p e D (c p) false),
    fac_prod h (fun p e => localWeighted p e D (c p) true)]
  have e : ∀ corr, (fs.map fun pe => localWeighted pe.1 pe.2 D (c pe.1) corr) =
      fs.map fun pe => lwF pe.1 pe.2 D (c pe.1) corr := fun corr =>
    List.map_congr_left (fun pe hpe => lwF_eq (h.prime pe hpe) _ _ _ _)
  rw [e, e]

theorem score_eq {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hnd : (discGen n fs).Nodup)
    (hcl : ℕ → ℕ) (hH : ∀ D ∈ discGen n fs, classBound D = hcl D) (c : ℕ → ℕ) :
    score n c = scoreF n fs hcl (fs.map fun pe => c pe.1) := by
  rw [score_eq0 h hnd, scoreF]
  congr 1
  exact List.map_congr_left (fun D hD => by rw [hH D hD])

theorem sum_le_sum_map {α : Type*} (l : List α) (f g : α → ℤ) (hfg : ∀ a ∈ l, f a ≤ g a) :
    (l.map f).sum ≤ (l.map g).sum := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (hfg a (by simp)) (ih fun b hb => hfg b (by simp [hb]))

theorem score_le {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hnd : (discGen n fs).Nodup)
    (hcl : ℕ → ℕ) (hH : ∀ D ∈ discGen n fs, classBound D ≤ hcl D) (c : ℕ → ℕ) :
    score n c ≤ scoreUB n fs hcl (fs.map fun pe => c pe.1) := by
  rw [score_eq0 h hnd, scoreUB]
  apply sum_le_sum_map
  intro D hD
  set x := xF fs D (fs.map fun pe => c pe.1)
  have h1 : (classBound D : ℤ) ≤ hcl D := by exact_mod_cast hH D hD
  have h0 : (0:ℤ) ≤ classBound D := by positivity
  calc (classBound D : ℤ) * x ≤ classBound D * max x 0 :=
        mul_le_mul_of_nonneg_left (le_max_left _ _) h0
    _ ≤ hcl D * max x 0 := mul_le_mul_of_nonneg_right h1 (le_max_right _ _)

/-! ## Threshold -/

def thrF (n : ℕ) (fs : List (ℕ × ℕ)) : ℤ :=
  let nu2 : ℕ := if n % 4 = 0 then 0 else
    (fs.map fun pe => if pe.1 = 2 then 1 else if pe.1 % 4 = 1 then 2 else 0).prod
  let nu3 : ℕ := if n % 9 = 0 then 0 else
    (fs.map fun pe => if pe.1 = 3 then 1 else if pe.1 % 3 = 1 then 2 else 0).prod
  ((fs.map fun pe => pe.1 ^ (pe.2 - 1) * (pe.1 + 1)).prod : ℕ) - 3 * (nu2 : ℤ) - 4 * (nu3 : ℤ) -
    6 * ((fs.map fun pe => Defs.cuspsF pe.1 pe.2).prod : ℕ)

theorem thr_eq {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) : threshold12 n = thrF n fs := by
  unfold threshold12 thrF Levels.psi
  have hp := fac_prod h (fun p e => p ^ (e - 1) * (p + 1))
  have h2 := fac_prod h (fun p _ => if p = 2 then 1 else if p % 4 = 1 then 2 else 0)
  have h3 := fac_prod h (fun p _ => if p = 3 then 1 else if p % 3 = 1 then 2 else 0)
  have hc := fac_prod h (fun p e => ((cuspsPP p e : ℕ) : ℤ))
  simp only [Nat.dvd_iff_mod_eq_zero, hp, h2, h3, hc]
  have hcf : (fs.map fun pe => ((cuspsPP pe.1 pe.2 : ℕ) : ℤ)).prod =
      (((fs.map fun pe => Defs.cuspsF pe.1 pe.2).prod : ℕ) : ℤ) := by
    rw [Nat.cast_list_prod, List.map_map]
    congr 1
    apply List.map_congr_left
    intro pe hpe
    simp [DefsSpec.cuspsF_eq (h.prime pe hpe)]
  rw [hcf]

/-! ## The checks -/

def negCheck (n : ℕ) (fs : List (ℕ × ℕ)) (hcl : ℕ → ℕ) : Bool :=
  decide (0 < thrF n fs) && decide (discGen n fs).Nodup &&
    (allSels fs).all fun cs => !selEven fs cs || decide (24 * scoreUB n fs hcl cs < thrF n fs)

theorem not_flagged {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hcl : ℕ → ℕ)
    (hH : ∀ D ∈ discGen n fs, classBound D ≤ hcl D) (hc : negCheck n fs hcl = true) :
    ¬ flagged n := by
  unfold negCheck at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true'] at hc
  obtain ⟨⟨hthr, hnd⟩, hall⟩ := hc
  rintro (hle | ⟨c, hsel, hge⟩)
  · rw [thr_eq h] at hle; omega
  · rw [evenSel_iff h] at hsel
    have hmem := map_mem_allSels (fun pe => c pe.1) fs (by
      have := hsel.1
      unfold typesOK at this
      rw [zipWith_map_self] at this
      simpa using this)
    rcases hall _ hmem with hodd | hlt
    · rw [hsel.2] at hodd; exact absurd hodd (by simp)
    · have := score_le h hnd hcl hH c
      rw [thr_eq h] at hge
      omega

def posCheck (n : ℕ) (fs : List (ℕ × ℕ)) (hcl : ℕ → ℕ) (cs : List ℕ) : Bool :=
  decide (thrF n fs ≤ 0) || (decide (discGen n fs).Nodup && typesOK fs cs && selEven fs cs &&
    decide (thrF n fs ≤ 24 * scoreF n fs hcl cs))

theorem flagged_of {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) (hcl : ℕ → ℕ)
    (hH : ∀ D ∈ discGen n fs, classBound D = hcl D) (c : ℕ → ℕ)
    (hc : posCheck n fs hcl (fs.map fun pe => c pe.1) = true) : flagged n := by
  unfold posCheck at hc
  simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hc
  rcases hc with hle | ⟨⟨⟨hnd, ht⟩, he⟩, hge⟩
  · left; rw [thr_eq h]; exact hle
  · right
    refine ⟨c, (evenSel_iff h c).mpr ⟨ht, he⟩, ?_⟩
    rw [thr_eq h, score_eq h hnd hcl hH c]
    exact hge

end Paper60.FullScanWork.Check69
