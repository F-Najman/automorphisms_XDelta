import Paper60.SectionEight.Central48Action
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.Abelianization.Defs

/-! # Order-five automorphisms of nonabelian groups of order 32

A nontrivial action forces the centre and the derived group to coincide
with the two fixed elements. Squares are then central. -/
namespace Paper60.X0Aut.Five32
open Subgroup MulAction
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

def fixed (f : MulAut G) : Subgroup G where
  carrier := {x | f x = x}
  one_mem' := map_one f
  mul_mem' {x y} hx hy := (map_mul f x y).trans (congrArg₂ (· * ·) hx hy)
  inv_mem' {x} hx := (map_inv f x).trans (congrArg Inv.inv hx)

private theorem small (hG : Nat.card G = 32) (f : MulAut G) (hf : orderOf f = 5)
    (H : Subgroup G) [H.Characteristic] (hH : Nat.card H ≤ 8) : H ≤ fixed f := by
  have hm := SectionEight.Central48.fixed_mod (X := G) (S := (H : Set G)) hf
    (fun g _ x hx => characteristic_iff_le_comap.mp (inferInstance : H.Characteristic) g hx)
  change Nat.card H % 5 = Nat.card ↥(H ⊓ fixed f : Subgroup G) % 5 at hm
  let L := H ⊓ fixed f
  have hd : Nat.card L ∣ Nat.card H := card_dvd_of_le inf_le_left
  have hpos : 0 < Nat.card H := Nat.card_pos
  have powers : ∀ a < 9, a ∣ 32 → a = 1 ∨ a = 2 ∨ a = 4 ∨ a = 8 := by decide
  have ha := powers _ (by omega : Nat.card H < 9) (H.card_subgroup_dvd_card.trans hG.dvd)
  have hb := powers _ (Nat.lt_succ_of_le ((Nat.le_of_dvd hpos hd).trans hH))
    (hd.trans (H.card_subgroup_dvd_card.trans hG.dvd))
  have he : Nat.card L = Nat.card H := by change Nat.card H % 5 = Nat.card L % 5 at hm; omega
  exact inf_eq_left.mp (eq_of_le_of_card_ge (show L ≤ H from inf_le_left) he.ge)

theorem structure_of_five (hG : Nat.card G = 32) (hn : ¬IsMulCommutative G)
    (f : MulAut G) (hf : orderOf f = 5) :
    Nat.card (center G) = 2 ∧ center G = fixed f ∧ _root_.commutator G ≤ center G := by
  have hp : IsPGroup 2 G := IsPGroup.of_card (n := 5) hG
  let : Group.IsNilpotent G := hp.isNilpotent
  have hF : Nat.card (fixed f) = 2 := by
    have hm := SectionEight.Central48.fixed_mod (X := G) (S := Set.univ) hf
      (fun _ _ _ _ => Set.mem_univ _)
    rw [Set.univ_inter, Nat.card_univ, hG] at hm
    change 32 % 5 = Nat.card (fixed f) % 5 at hm
    have hd := (fixed f).card_subgroup_dvd_card
    rw [hG] at hd
    have hne : Nat.card (fixed f) ≠ 32 := by
      intro h
      have he := eq_of_le_of_card_ge (show fixed f ≤ ⊤ from le_top) (by rw [card_top,hG,h])
      have : f = 1 := MulEquiv.ext fun x => show x ∈ fixed f from by rw [he]; trivial
      rw [this,orderOf_one] at hf
      contradiction
    have test : ∀ a < 33, a ∣ 32 → 32 % 5 = a % 5 → a ≠ 32 → a = 2 := by decide
    exact test _ (Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)) hd hm hne
  have hz : Nat.card (center G) ≤ 8 := by
    have hi := (center G).index_mul_card
    rw [hG] at hi
    have h1 : (center G).index ≠ 1 :=
      fun h => hn (center_eq_top_iff.mp (index_eq_one.mp h))
    have h2 : (center G).index ≠ 2 := by
      intro h
      have : IsCyclic (G ⧸ center G) := isCyclic_of_prime_card (p := 2)
        ((center G).index_eq_card.symm.trans h)
      exact hn (isMulCommutative_of_isCyclic_quotient_center_self G)
    have h3 : (center G).index ≠ 3 := by intro h; rw [h] at hi; omega
    have h0 := (center G).index_pos
    nlinarith [show 4 ≤ (center G).index by omega]
  have hdiv := Group.IsNilpotent.prime_dvd_card_center
    (show 2 ∣ Nat.card G by rw [hG]; decide)
  have he := eq_of_le_of_card_ge (small hG f hf (center G) hz)
    (by rw [hF]; exact Nat.le_of_dvd Nat.card_pos hdiv)
  refine ⟨he ▸ hF,he,?_⟩
  rw [he]
  apply small hG f hf
  obtain ⟨U,hU,hN⟩ := Group.IsNilpotent.exists_normal_index_eq_of_dvd_card
    (show 4 ∣ Nat.card G by rw [hG]; decide)
  have : IsMulCommutative (G ⧸ U) := IsPGroup.isMulCommutative_of_card_eq_prime_sq
    (p := 2) (U.index_eq_card.symm.trans hU)
  have hd := Group.Abelianization.commutator_le_ker (QuotientGroup.mk' U)
  rw [QuotientGroup.ker_mk'] at hd
  have hi := U.index_mul_card
  rw [hG,hU] at hi
  exact (Nat.le_of_dvd Nat.card_pos (card_dvd_of_le hd)).trans (by omega)

theorem dichotomy (hZ : Nat.card (center G) = 2) (z : G) (hz : z ∈ center G) (hne : z ≠ 1)
    {x : G} (hx : x ∈ center G) : x = 1 ∨ x = z := by
  have he : ({1,z} : Set G) = center G := by
    refine Set.eq_of_subset_of_ncard_le (by simp [Set.insert_subset_iff,hz]) ?_ (Set.toFinite _)
    rw [← Nat.card_coe_set_eq]
    change Nat.card (center G) ≤ _
    rw [hZ, Set.ncard_insert_of_notMem (by simpa using hne.symm), Set.ncard_singleton]
  change x ∈ ({1,z} : Set G)
  rw [he]; exact hx

theorem swap (hZ : Nat.card (center G) = 2) (hD : _root_.commutator G ≤ center G)
    (z : G) (hz : z ∈ center G) (hne : z ≠ 1) (a b : G) (h : ¬ Commute a b) :
    a * b = z * (b * a) := by
  have hm : ⁅a,b⁆ ∈ center G := hD (commutator_mem_commutator (mem_top a) (mem_top b))
  rcases dichotomy hZ z hz hne hm with he|he
  · exact (h (commutatorElement_eq_one_iff_mul_comm.mp he)).elim
  rw [← he,commutatorElement_def]
  group

theorem central_squares (hZ : Nat.card (center G) = 2) (hD : _root_.commutator G ≤ center G)
    (x : G) : x^2 ∈ center G := by
  have hn : Nontrivial (center G) := Finite.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨z,hz⟩ := exists_ne (1 : center G)
  have hz2 : (z : G)^2 = 1 := congrArg (center G).subtype
    (show z^2 = 1 by rw [← hZ]; exact pow_card_eq_one')
  apply mem_center_iff.mpr
  intro y
  by_cases hc : Commute y x
  · exact (hc.pow_right 2).eq
  have he := swap hZ hD z z.2 (fun h => hz (Subtype.ext h)) y x hc
  rw [sq, ← mul_assoc, he, mul_assoc (z : G), mul_assoc x, he, ← mul_assoc x,
    mem_center_iff.mp z.2 x, ← mul_assoc, ← mul_assoc, ← mul_assoc (z : G) (z : G), ← sq (z : G), hz2, one_mul]

end Paper60.X0Aut.Five32
