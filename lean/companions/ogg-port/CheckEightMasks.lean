import CheckEightScore
import CheckEightFibers

/-! # Subgroup calculations for Section 8

The proposed multiplicity is φ(index) on cyclic quotients and zero
elsewhere. Only the checked sums over larger subgroups are used to
certify these numbers. No cyclicity oracle is needed.
-/

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 2600000
set_option maxRecDepth 8000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Kernel
open Paper60.IndependentWork.GenusEnumeration
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.EvenCharacterTypes
open SectionSeven FullScanWork FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Local69
open CharacterHeckeWork CongruenceSubgroup TauCeti
open scoped Classical
variable {N : ℕ} [NeZero N] {m : ℕ}

abbrev Rows := List (ℕ × ℕ)

def multiplicity (n : ℕ) (e : ℕ × ℕ) : ℕ :=
  let i := n.totient / e.2
  if (unitsL n).any (fun x => orderCertB n e.1 x i) then i.totient else 0

def sumAbove (l : Rows) (m : ℕ) (f : ℕ × ℕ → ℕ) : ℕ :=
  (l.map fun e => if m &&& e.1 == m then f e else 0).sum

def consistent (n : ℕ) (l : Rows) : Bool :=
  l.all fun e => sumAbove l e.1 (multiplicity n) == n.totient / e.2

def bound (n : ℕ) (fs : Rows) (t : ℕ) (f : Improvement) (l : Rows) (m : ℕ) : ℕ :=
  sumAbove l m fun e => multiplicity n e * scoreB n fs t f e.1 e.2

theorem le_mask_iff {a b : ℕ} (ha : validB N a = true) (hb : validB N b = true) :
    maskSub a ha ≤ maskSub b hb ↔ a &&& b = a := by
  constructor
  · intro h
    refine Nat.eq_of_testBit_eq fun x => ?_
    rw [Nat.testBit_and]
    by_cases hx : a.testBit x = true
    · have hlt : x < N := by
        by_contra! hle
        rw [Nat.testBit_lt_two_pow ((validB_lt ha).trans_le
          (Nat.pow_le_pow_right (by norm_num) hle))] at hx
        contradiction
      have hy : ZMod.unitOfCoprime x (validB_cop ha hlt hx) ∈ maskSub a ha := by
        rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt]
        exact hx
      have hz := h hy
      rw [mem_maskSub, ZMod.coe_unitOfCoprime, ZMod.val_natCast_of_lt hlt] at hz
      simp [hx, hz]
    · simp [hx]
  · intro h u hu
    have hh := congrArg (fun z : ℕ => z.testBit (u : ZMod N).val) h
    simp only [Nat.testBit_and, mem_maskSub.mp hu, Bool.true_and] at hh
    exact mem_maskSub.mpr hh

variable {l : Rows} (hc : checkB N l = true)
abbrev Entry (l : Rows) := {e // e ∈ l}

noncomputable def groupOf (hc : checkB N l = true) (i : Entry l) :=
  maskSub i.val.1 (checkB_valid hc i.property)

theorem index_eq (i : Entry l) : (groupOf hc i).index = N.totient / i.val.2 := by
  rw [groupOf, index_maskSub, checkB_size hc i.property]

theorem groupOf_injective : Function.Injective (groupOf hc) := by
  intro i j h
  have he := maskSub_injective _ _ h
  have hs : i.val.2 = j.val.2 := by rw [checkB_size hc i.2, checkB_size hc j.2, he]
  exact Subtype.ext (Prod.ext he hs)

theorem sumAbove_eq (i : Entry l) (f : ℕ × ℕ → ℕ) :
    sumAbove l i.val.1 f = ∑ j : Entry l, if groupOf hc i ≤ groupOf hc j then f j.val else 0 := by
  have hall : l.attach.toFinset = (Finset.univ : Finset (Entry l)) := by ext; simp
  rw [← hall, List.sum_toFinset _ (checkB_nodup hc).attach, sumAbove, ← List.attach_map_val]
  congr 1
  apply List.map_congr_left
  intro j _
  simp only [groupOf, le_mask_iff, beq_iff_eq]

theorem finrank_le_bound {fs : Rows} {t : ℕ} {f : Improvement} (h2 : 2 ≤ N)
    (ht : (N, t) ∈ eightTrivial) (hn : N ≤ 10^7)
    (hf : FacOK N fs) (hd : (discGen N fs).Nodup) (himp : Sound N fs f)
    (hw : consistent N l = true) (i : Entry l) :
    Module.finrank ℂ (cmSubspaceDelta N (groupOf hc i)) ≤ bound N fs t f l i.val.1 := by
  have hall : ∀ K : Subgroup (ZMod N)ˣ, -1 ∈ K → ∃ j, groupOf hc j = K := by
    intro K hs
    obtain ⟨e, he, hv, heq⟩ := checkB_complete hc h2 K hs
    exact ⟨⟨e, he⟩, heq⟩
  have hsum (j : Entry l) :
      (∑ k : Entry l, if groupOf hc j ≤ groupOf hc k then multiplicity N k.val else 0) =
        (groupOf hc j).index := by
    rw [← sumAbove_eq, index_eq]
    exact of_decide_eq_true (by simpa using List.all_eq_true.mp hw j.val j.2)
  rw [bound, sumAbove_eq hc i]
  refine cm_of_fibers (groupOf hc) (groupOf_injective hc)
    (fun j => neg_one_mem_maskSub _) hall (fun j => multiplicity N j.val)
    (fun j => scoreB N fs t f j.val.1 j.val.2) hsum ?_ i
  intro j _ χ hk
  rw [checkB_size hc j.2]
  exact le_scoreB himp ht hn hf hd (checkB_valid hc j.2) χ hk

#print axioms finrank_le_bound
end Paper60.OggPort.Scan.Kernel
