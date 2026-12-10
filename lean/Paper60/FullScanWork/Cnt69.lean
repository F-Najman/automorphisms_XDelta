import Paper60.FullScanWork.Class69
import Paper60.FullScanWork.Nrm69

/-! # A fast exact class-number count

`cntH D s` counts the pairs of `abSet D s` with `Nat` loops (`b = j + 1 - a`, `j < 2a`);
`cntH_eq : cntH D s = (abSet D s).card`, hence `classBound D = cntH D s` for `3 ≤ D ≤ 10^7`,
`D < 3(s+1)²` (`classBound_cnt`). -/

namespace Paper60.FullScanWork.Cnt69

open Paper60.CMScanSpec Paper60.FullScanWork.Class69 Paper60.FullScanWork.Nrm69

def tst (D a j : Nat) : Bool :=
  let u := cond (Nat.ble a (Nat.add j 1)) (Nat.sub (Nat.add j 1) a) (Nat.sub (Nat.sub a 1) j)
  let v := Nat.add (Nat.mul u u) D
  Nat.beq (Nat.mod v (Nat.mul 4 a)) 0 && Nat.ble a (Nat.div v (Nat.mul 4 a)) &&
    (!(Nat.beq a (Nat.div v (Nat.mul 4 a))) || Nat.ble a (Nat.add j 1))

def cntJ (D a : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun j acc => Nat.add acc (cond (tst D a j) 1 0)) (Nat.mul 2 a)

def cntH (D s : Nat) : Nat :=
  Nat.rec (motive := fun _ => Nat) 0 (fun i acc => Nat.add acc (cntJ D (Nat.add i 1))) s

theorem cntJ_eq (D a : ℕ) : cntJ D a = ((Finset.range (2 * a)).filter fun j => tst D a j = true).card := by
  unfold cntJ
  simp only [mul_d]
  generalize 2 * a = k
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Finset.range_add_one, Finset.filter_insert]
    show Nat.add (Nat.rec (motive := fun _ => Nat) 0
      (fun j acc => Nat.add acc (cond (tst D a j) 1 0)) k) (cond (tst D a k) 1 0) = _
    rw [ih]
    have hk : k ∉ (Finset.range k).filter fun j => tst D a j = true := by simp
    cases h : tst D a k
    · simp [add_d]
    · simp [add_d, Finset.card_insert_of_notMem hk]

theorem cntH_eq_sum (D s : ℕ) : cntH D s = ∑ i ∈ Finset.range s, cntJ D (i + 1) := by
  unfold cntH
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [Finset.sum_range_succ, ← ih]
    rfl

/-- The test agrees with `abPred` at `b = j + 1 - a`. -/
theorem tst_iff {D a j : ℕ} (ha : 1 ≤ a) (hj : j < 2 * a) :
    tst D a j = true ↔ abPred D ((a:ℤ), (j:ℤ) + 1 - a) := by
  unfold tst abPred cOf
  simp only [add_d, sub_d, mul_d, mod_d, div_d, beq_d, ble_d, cond_d, Bool.and_eq_true,
    Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq, decide_eq_false_iff_not]
  set u : ℕ := if a ≤ j + 1 then j + 1 - a else a - 1 - j with hu
  have hbb : ((j:ℤ) + 1 - a) * ((j:ℤ) + 1 - a) = ((u * u : ℕ) : ℤ) := by
    rw [hu]; split_ifs with h
    · push_cast [h]; ring
    · push_cast [show 1 ≤ a by omega, show j ≤ a - 1 by omega]; ring
  have hv : ((j:ℤ) + 1 - a) * ((j:ℤ) + 1 - a) + (D:ℤ) = ((u * u + D : ℕ) : ℤ) := by
    rw [hbb]; push_cast; ring
  have h4 : (4 * (a:ℤ)) = ((4 * a : ℕ) : ℤ) := by push_cast; ring
  rw [hv, h4]
  have hmod : ((u * u + D : ℕ) : ℤ) % ((4 * a : ℕ) : ℤ) = (((u * u + D) % (4 * a) : ℕ) : ℤ) := by
    push_cast; rfl
  have hdiv : ((u * u + D : ℕ) : ℤ) / ((4 * a : ℕ) : ℤ) = (((u * u + D) / (4 * a) : ℕ) : ℤ) := by
    push_cast; rfl
  rw [hmod, hdiv]
  constructor
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by omega, by omega, by exact_mod_cast h1, by exact_mod_cast h2, ?_⟩
    rcases h3 with h3 | h3
    · left; exact_mod_cast h3
    · right; omega
  · rintro ⟨-, -, h1, h2, h3⟩
    refine ⟨⟨by exact_mod_cast h1, by exact_mod_cast h2⟩, ?_⟩
    rcases h3 with h3 | h3
    · left; exact_mod_cast h3
    · right; omega

theorem card_filter_product {α β : Type*} [DecidableEq α] [DecidableEq β] (s : Finset α)
    (t : Finset β) (p : α × β → Prop) [DecidablePred p] :
    ((s ×ˢ t).filter p).card = ∑ a ∈ s, (t.filter fun b => p (a, b)).card := by
  rw [Finset.card_filter, Finset.sum_product]
  congr 1; ext a; rw [Finset.card_filter]

theorem slice_eq {D s a : ℕ} (ha : 1 ≤ a) (has : a ≤ s) :
    ((Finset.Icc (-(s:ℤ)) s).filter fun b => abPred D ((a:ℤ), b)) =
      ((Finset.range (2 * a)).filter fun j => tst D a j = true).image
        (fun j : ℕ => (j:ℤ) + 1 - a) := by
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨-, hp⟩
    have h1 := hp.1
    have h2 := hp.2.1
    refine ⟨(b + a - 1).toNat, ⟨by omega, ?_⟩, by omega⟩
    rw [tst_iff ha (by omega)]
    have : ((b + a - 1).toNat : ℤ) + 1 - a = b := by omega
    rw [this]; exact hp
  · rintro ⟨j, ⟨hj, ht⟩, rfl⟩
    rw [tst_iff ha hj] at ht
    exact ⟨⟨by omega, by omega⟩, ht⟩

theorem cntH_eq (D s : ℕ) : cntH D s = (abSet D s).card := by
  unfold abSet
  rw [card_filter_product, cntH_eq_sum]
  have himg : Finset.Icc (1:ℤ) s = (Finset.range s).image (fun i : ℕ => (i:ℤ) + 1) := by
    ext a
    simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨(a - 1).toNat, by omega, by omega⟩
    · rintro ⟨i, hi, rfl⟩; omega
  rw [himg, Finset.sum_image (fun x _ y _ h => by simpa using h)]
  apply Finset.sum_congr rfl
  intro i hi
  rw [Finset.mem_range] at hi
  have e : ((i:ℤ) + 1) = ((i + 1 : ℕ) : ℤ) := by push_cast; ring
  rw [e, slice_eq (by omega) (by omega), Finset.card_image_of_injective _
    (fun x y h => by simpa using h), cntJ_eq]

theorem classBound_cnt {D s : ℕ} (hD : 3 ≤ D) (hD7 : D ≤ 10^7) (hs : D < 3 * (s+1)^2) :
    classBound D = cntH D s := by
  rw [cntH_eq]; exact classBound_eq D s hD hD7 hs

end Paper60.FullScanWork.Cnt69
