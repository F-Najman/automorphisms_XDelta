import Paper60.FullScanWork.X69
import Paper60.FullScanWork.Cnt69
import Paper60.FullScanWork.Neg69

/-! # Certified class-number trees and the separately certified levels (Proposition 6.9)

* `ctOK T = true → CTOK T`: every node `(D, h)` of the search tree is checked by the fast
  reduced-form count `cntH` (`Cnt69.classBound_cnt`), so `classBound D = h`.
* `slV T n = true → ¬ flagged n`: factorization re-checked (`facB`), then the exhaustive
  parity-aware search `negCheck` (signed unit correction included) with exact class numbers
  from `T` and the Lemma 6.5 bound `formulaK` for discriminants not in `T`.
* `runL_append`: runs of the smooth-part scan compose, so the scan can be sharded. -/

namespace Paper60.FullScanWork.CT69

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork
open Mem69 Cnt69 Crude69 Check69 Fac69 Verdict69 Disc69 Nrm69 X69

set_option linter.deprecated false

def sOf (D : Nat) : Nat := sqA (Nat.div D 3)

/-- Check of a single tree entry. -/
def entC (D h : Nat) : Bool :=
  Nat.ble 3 D && Nat.ble D 10000000 &&
    Nat.blt D (Nat.mul 3 (Nat.mul (Nat.add (sOf D) 1) (Nat.add (sOf D) 1))) &&
    Nat.beq (cntH D (sOf D)) h

theorem entC_sound {D h : ℕ} (hc : entC D h = true) : classBound D = h := by
  unfold entC at hc
  simp only [Bool.and_eq_true, ble_d, blt_d, beq_d, add_d, mul_d, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨h3, h7⟩, hs⟩, hh⟩ := hc
  rw [classBound_cnt h3 (by norm_num; omega) (by rw [sq]; exact hs), hh]

def ctOKImpl : CT → Bool
  | .lf => true
  | .nd D h l r => entC D h && ctOKImpl l && ctOKImpl r

/-- Recursor form (cheap for the kernel). -/
@[implemented_by ctOKImpl]
def ctOK (T : CT) : Bool :=
  CT.rec (motive := fun _ => Bool) true (fun D h _ _ il ir => entC D h && il && ir) T

theorem CTOK_lf : CTOK CT.lf := by intro p hp; simp [CT.pairs] at hp

theorem CTOK_nd {D h : ℕ} {l r : CT} (he : entC D h = true) (hl : CTOK l) (hr : CTOK r) :
    CTOK (.nd D h l r) := by
  intro p hp
  simp only [CT.pairs, List.mem_cons, List.mem_append] at hp
  rcases hp with rfl | hp | hp
  · exact entC_sound he
  · exact hl p hp
  · exact hr p hp

theorem ctOK_sound : ∀ T : CT, ctOK T = true → CTOK T
  | .lf, _ => CTOK_lf
  | .nd D h l r, hc => by
    have e : ctOK (.nd D h l r) = (entC D h && ctOK l && ctOK r) := rfl
    rw [e] at hc
    simp only [Bool.and_eq_true] at hc
    exact CTOK_nd hc.1.1 (ctOK_sound l hc.1.2) (ctOK_sound r hc.2)

/-! ## Class-number function from a tree -/

def hclT (T : CT) (D : Nat) : Nat := cond (Nat.beq (look T D) 0) (formulaK D) (look T D)

theorem hclT_ok {T : CT} (hT : CTOK T) {n : ℕ} {fs : List (ℕ × ℕ)} (h : FacOK n fs) :
    ∀ D ∈ discGen n fs, classBound D ≤ hclT T D := by
  intro D hD
  unfold hclT
  simp only [beq_d, cond_d, decide_eq_true_eq]
  split_ifs with h0
  · exact formula_ok h D hD
  · exact le_of_eq (hT _ (look_mem T D h0))

/-! ## Separately certified levels -/

def slV (T : CT) (n : Nat) : Bool :=
  let fs := factorL n
  facB n fs && negCheck n fs (hclT T)

theorem slV_sound {T : CT} (hT : CTOK T) {n : ℕ} (hv : slV T n = true) : ¬ flagged n := by
  unfold slV at hv
  simp only [Bool.and_eq_true] at hv
  have h := facB_sound hv.1
  exact not_flagged h _ (hclT_ok hT h) hv.2

theorem good_of_list {T : CT} (hT : CTOK T) {L : List ℕ} (hv : L.all (slV T) = true) :
    ∀ m ∈ L, Good m :=
  fun m hm _ _ => slV_sound hT (List.all_eq_true.mp hv m hm)

/-! ## Composition of scan runs -/

theorem runL_append {T : CT} {SL : List ℕ} :
    ∀ (L1 L2 : List (List ℕ)) (a b : ℕ), runL T SL L1 = some a → runL T SL L2 = some b →
      runL T SL (L1 ++ L2) = some (a + b)
  | [], L2, a, b, h1, h2 => by
    simp only [runL, Option.some.injEq] at h1; subst h1; simpa using h2
  | es :: L1, L2, a, b, h1, h2 => by
    unfold runL at h1
    cases hx : xchk T SL es with
    | none => rw [hx] at h1; simp at h1
    | some u =>
    cases hl : runL T SL L1 with
    | none => rw [hx, hl] at h1; simp at h1
    | some v =>
    rw [hx, hl] at h1
    simp only [Option.some.injEq] at h1
    subst h1
    have := runL_append L1 L2 v b hl h2
    show runL T SL (es :: (L1 ++ L2)) = _
    unfold runL
    rw [hx, this]
    simp only [Option.some.injEq]; ring

/-- Strictly increasing lists (a cheap distinctness certificate). -/
def incr : List Nat → Bool
  | a :: b :: l => Nat.blt a b && incr (b :: l)
  | _ => true

theorem incr_pairwise : ∀ l : List ℕ, incr l = true → l.Pairwise (· < ·)
  | [], _ => List.Pairwise.nil
  | [a], _ => List.pairwise_singleton _ a
  | a :: b :: l, h => by
    simp only [incr, Bool.and_eq_true, blt_d, decide_eq_true_eq] at h
    have ih := incr_pairwise (b :: l) h.2
    refine List.Pairwise.cons ?_ ih
    intro c hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact h.1
    · exact lt_trans h.1 (List.rel_of_pairwise_cons ih hc)

theorem incr_ne {l : List ℕ} (h : incr l = true) : l.Pairwise (· ≠ ·) :=
  (incr_pairwise l h).imp (fun h => ne_of_lt h)

end Paper60.FullScanWork.CT69
