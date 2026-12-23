import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Subgroup.Centralizer
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases

/-! # Squares in an abelian normal closure of a quartic generator -/

namespace Paper60.SectionEight.ThirtyQuarticClosure

open Subgroup Group

variable {A : Type*} [Group A] [Finite A]

/-- An abelian subgroup of exponent four containing the rotation square
has at least three cosets in the group containing the dihedral pair. -/
private theorem small (L F : Subgroup A) (hl : Nat.card L = 128) (hle : F ≤ L)
    (hc : F ≤ centralizer (F : Set A)) (h4 : ∀ a ∈ F, a ^ 4 = 1)
    {t w : A} (ht : t ∈ L) (hw : w ∈ L) (ho : orderOf t = 8)
    (hinv : w * t * w⁻¹ = t⁻¹) (hk : t ^ 2 ∈ F) : Nat.card F < 64 := by
  have ht' : t ∉ F := by
    intro h
    have := orderOf_dvd_iff_pow_eq_one.mpr (h4 _ h)
    rw [ho] at this
    contradiction
  have href {u : A} (hu : u * t * u⁻¹ = t⁻¹) : u ∉ F := by
    intro h
    have heq : MulAut.conj u (t ^ 2) = t ^ 2 := by
      rw [MulAut.conj_apply, ← hc h _ hk, mul_inv_cancel_right]
    rw [map_pow, show MulAut.conj u t = t⁻¹ from hu, inv_pow] at heq
    have hh : t ^ 4 = 1 := by
      rw [show 4 = 2 * 2 by decide, pow_mul, sq]
      exact (congrArg (fun x => x * t ^ 2) heq.symm).trans (inv_mul_cancel _)
    rw [← orderOf_dvd_iff_pow_eq_one, ho] at hh
    contradiction
  let S := F.subgroupOf L
  have hp := S.index_pos
  have hi : 3 ≤ S.index := by
    by_contra! h
    rcases (show S.index = 1 ∨ S.index = 2 by omega) with h1 | h2
    · exact ht' (show (⟨t,ht⟩ : L) ∈ S by rw [index_eq_one.mp h1]; trivial)
    have htw : t * w ∉ F := href (by
      calc
        _ = t * (w * t * w⁻¹) * t⁻¹ := by group
        _ = _ := by rw [hinv]; group)
    apply htw
    change (⟨t,ht⟩ : L) * ⟨w,hw⟩ ∈ S
    exact (mul_mem_iff_of_index_two h2).mpr (iff_of_false ht' (href hinv))
  have hm := S.index_mul_card
  have he : Nat.card S = Nat.card F := Nat.card_congr (subgroupOfEquivOfLe hle).toEquiv
  rw [he, hl] at hm
  have := Nat.mul_le_mul_right (Nat.card F) hi
  omega

/-- If the conjugacy class of the involution has three elements, the
squares in the abelian normal closure are exactly these elements and one. -/
theorem squares (L : Subgroup A) (hl : Nat.card L = 128)
    {t w : A} (ht : t ∈ L) (hw : w ∈ L) (ho : orderOf t = 8)
    (hinv : w * t * w⁻¹ = t⁻¹) (hc : (conjugatesOf (t ^ 4)).ncard = 3)
    (hle : normalClosure {t ^ 2} ≤ L)
    (hcomm : normalClosure {t ^ 2} ≤ centralizer (normalClosure {t ^ 2} : Set A))
    {a b : A} (ha : a ∈ normalClosure {t ^ 2}) (hb : b ∈ normalClosure {t ^ 2}) :
    a ^ 2 * b ^ 2 = 1 ∨ IsConj (t ^ 4) (a ^ 2 * b ^ 2) := by
  let F := normalClosure ({t ^ 2} : Set A)
  have hk : t ^ 2 ∈ F := subset_normalClosure (Set.mem_singleton _)
  have h4 (x : A) (hx : x ∈ F) : x ^ 4 = 1 := by
    change x ∈ closure (conjugatesOfSet {t ^ 2}) at hx
    induction hx using Subgroup.closure_induction with
    | mem a ha =>
      obtain ⟨b,hb,h⟩ := mem_conjugatesOfSet_iff.mp ha
      rw [show b = t ^ 2 from hb] at h
      obtain ⟨g, rfl⟩ := isConj_iff.mp h
      change MulAut.conj g (t ^ 2) ^ 4 = 1
      rw [← map_pow, ← pow_mul, show 2 * 4 = orderOf t from ho.symm, pow_orderOf_eq_one, map_one]
    | one => exact one_pow _
    | mul a b ha hb ia ib =>
      have h : Commute a b := hcomm hb a ha
      rw [h.mul_pow, ia, ib, one_mul]
    | inv a _ ih => rw [inv_pow, ih, inv_one]
  have hsmall := small L F hl hle hcomm h4 ht hw ho hinv hk
  let f : F →* A :=
    { toFun := fun x => x.val ^ 2
      map_one' := one_pow _
      map_mul' := fun x y => (show Commute x.val y.val from hcomm y.property x x.property).mul_pow 2 }
  have hkf : f.range ≤ f.ker.map F.subtype := by
    rintro _ ⟨x,rfl⟩
    refine ⟨x ^ 2, ?_, rfl⟩
    change (x.val ^ 2) ^ 2 = 1
    rw [← pow_mul]
    exact h4 _ x.property
  have hu := card_le_of_le hkf
  rw [card_map_of_injective F.subtype_injective] at hu
  have hm := card_ker_mul_card_range f
  have hd := (card_range_dvd f).trans (card_dvd_of_le hle)
  rw [hl] at hd
  have hbound : Nat.card f.range ≤ 4 := by
    have hb : Nat.card f.range < 8 := by
      by_contra! h
      have := Nat.mul_le_mul (h.trans hu) h
      omega
    interval_cases Nat.card f.range <;> first | decide | contradiction
  let T := insert (1 : A) (conjugatesOf (t ^ 4))
  have he : T = (f.range : Set A) := by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.toFinite _)
    · apply Set.insert_subset (one_mem _)
      intro y hy
      obtain ⟨g,rfl⟩ := isConj_iff.mp hy
      refine ⟨⟨_,Normal.conj_mem _ hk g⟩, ?_⟩
      change MulAut.conj g (t ^ 2) ^ 2 = MulAut.conj g (t ^ 4)
      rw [← map_pow, ← pow_mul]
    · have hne : (1 : A) ∉ conjugatesOf (t ^ 4) := by
        intro h
        have h' := isConj_one_left.mp h
        rw [← orderOf_dvd_iff_pow_eq_one, ho] at h'
        contradiction
      unfold T
      rw [Set.ncard_insert_of_notMem hne, hc, ← Nat.card_coe_set_eq]
      exact hbound
  change a ^ 2 * b ^ 2 ∈ T
  rw [he]
  exact f.range.mul_mem ⟨⟨a,ha⟩,rfl⟩ ⟨⟨b,hb⟩,rfl⟩

end Paper60.SectionEight.ThirtyQuarticClosure
