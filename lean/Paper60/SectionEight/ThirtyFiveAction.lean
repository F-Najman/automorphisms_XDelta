import Mathlib.GroupTheory.PGroup
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.IntervalCases

/-! # Conjugation on an orbit of five involutions -/

namespace Paper60.SectionEight.ThirtyFiveAction

open Group Subgroup Equiv Equiv.Perm

variable {A : Type*} [Group A] [Finite A]

/-- An element of order eight acts with order at most four on five letters. -/
theorem fourth_in_core (L : Subgroup A) (hi : L.index = 5)
    (t : A) (ht : orderOf t = 8) : t ^ 4 ∈ L.normalCore := by
  classical
  let Y := A ⧸ L
  let : Fintype Y := Fintype.ofFinite Y
  let f := MulAction.toPermHom A Y
  have hc : Fintype.card Y = 5 :=
    (Nat.card_eq_fintype_card (α := Y)).symm.trans (L.index_eq_card.symm.trans hi)
  rw [normalCore_eq_ker, MonoidHom.mem_ker, map_pow]
  change f t ^ 4 = 1
  rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
  intro m hm
  have hu := (Multiset.le_sum_of_mem hm).trans (sum_cycleType_le (f t))
  have hl := two_le_of_mem_cycleType hm
  have hd := (dvd_of_mem_cycleType hm).trans ((orderOf_map_dvd f t).trans ht.dvd)
  rw [hc] at hu
  interval_cases m <;> first | decide | contradiction

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- An automorphism of a group of order eight whose fifth power is the
identity fixes every element. The fixed subgroup has size 3 modulo 5. -/
theorem centralizes_eight (E : Subgroup A) [E.Normal] (he : Nat.card E = 8)
    (g : A) (hg : orderOf g = 5) (z : A) (hz : z ∈ E) : Commute g z := by
  let P := zpowers g
  let f : P →* MulAut E := MulAut.conjNormal.comp P.subtype
  let : MulAction P E := MulAction.compHom E f
  let F : Subgroup E :=
    { carrier := MulAction.fixedPoints P E
      one_mem' := fun a => map_one (f a)
      mul_mem' := fun {x y} hx hy a => (map_mul (f a) x y).trans
        (congrArg₂ (· * ·) (hx a) (hy a))
      inv_mem' := fun {x} hx a => (map_inv (f a) x).trans (congrArg Inv.inv (hx a)) }
  have hp : IsPGroup 5 P := IsPGroup.of_card (n := 1) (by rw [Nat.card_zpowers, hg, pow_one])
  have hm : Nat.card E % 5 = Nat.card F % 5 := hp.card_modEq_card_fixedPoints E
  have hd := F.card_subgroup_dvd_card
  rw [he] at hm hd
  have hu := Nat.le_of_dvd (by decide : 0 < 8) hd
  have hf : Nat.card F = 8 := by interval_cases Nat.card F <;> first | rfl | contradiction
  have ht := eq_of_le_of_card_ge (show F ≤ ⊤ from le_top) (by rw [card_top, hf, he])
  have hx : (⟨z,hz⟩ : E) ∈ F := by rw [ht]; trivial
  have hh : g * z * g⁻¹ = z := congrArg Subtype.val (hx (⟨g,mem_zpowers g⟩ : P))
  exact mul_inv_eq_iff_eq_mul.mp hh

omit [Finite A] in
/-- If an involution belongs to the core of its centralizer, all its
conjugates commute and the subgroup they generate has exponent two. -/
theorem square_one {z : A} (hz : z ^ 2 = 1)
    (hc : z ∈ (centralizer {z}).normalCore)
    {x : A} (hx : x ∈ normalClosure {z}) : x ^ 2 = 1 := by
  let L := (centralizer {z}).normalCore
  have he : normalClosure {z} ≤ L := normalClosure_le_normal (Set.singleton_subset_iff.mpr hc)
  have hc' : normalClosure {z} ≤ centralizer (L : Set A) := by
    apply normalClosure_le_normal
    apply Set.singleton_subset_iff.mpr
    intro a ha
    exact (mem_centralizer_singleton_iff.mp ((centralizer {z}).normalCore_le ha)).eq
  change x ∈ closure (conjugatesOfSet {z}) at hx
  induction hx using Subgroup.closure_induction with
  | mem a ha =>
    obtain ⟨b,hb,h⟩ := mem_conjugatesOfSet_iff.mp ha
    obtain rfl : b = z := hb
    obtain ⟨g, rfl⟩ := isConj_iff.mp h
    change MulAut.conj g b ^ 2 = 1
    rw [← map_pow, hz, map_one]
  | one => exact one_pow _
  | mul a b ha hb ia ib =>
    have h : Commute a b := hc' hb a (he ha)
    rw [h.mul_pow, ia, ib, one_mul]
  | inv a _ ih => rw [inv_pow, ih, inv_one]

/-- A dihedral pair with rotation of order eight still has image of
order at least eight modulo any normal subgroup of exponent two. -/
theorem dihedral_bound (L E : Subgroup A) [E.Normal] (hle : E ≤ L)
    (hexp : ∀ a ∈ E, a ^ 2 = 1) {t w : A} (ht : t ∈ L) (hw : w ∈ L)
    (hz : t ^ 4 ∈ E) (ho : orderOf t = 8) (hinv : w * t * w⁻¹ = t⁻¹) (hL : Nat.card L = 64) :
    Nat.card E ≤ 8 := by
  let f := QuotientGroup.mk' E
  have hn : f t ^ 2 ≠ 1 := by
    intro h
    rw [← map_pow] at h
    have hh := hexp _ (QuotientGroup.eq_one_iff _ |>.mp h)
    rw [← pow_mul, ← orderOf_dvd_iff_pow_eq_one, ho] at hh
    contradiction
  have h4 : orderOf (f t) = 4 := by
    have h4 : f t ^ 4 = 1 := by
      rw [← map_pow]
      exact (QuotientGroup.eq_one_iff _).mpr hz
    exact orderOf_eq_prime_pow (p := 2) (n := 1) hn h4
  have hnot : f w ∉ zpowers (f t) := by
    intro h
    obtain ⟨n, he⟩ := mem_zpowers_iff.mp h
    have hc : Commute (f t) (f w) := he ▸ (Commute.refl (f t)).zpow_right n
    have heq := congrArg f hinv
    rw [map_mul, map_mul, map_inv, map_inv, ← hc.eq, mul_inv_cancel_right] at heq
    exact hn ((sq _).trans ((congrArg (fun x => x * f t) heq).trans (inv_mul_cancel _)))
  have hs : zpowers (f t) < L.map f :=
    lt_of_le_not_ge (zpowers_le.mpr (mem_map_of_mem f ht))
      (fun h => hnot (h (mem_map_of_mem f hw)))
  have hh : Nat.card (zpowers (f t)) < Nat.card (L.map f) :=
    lt_of_not_ge (fun h => hs.ne (eq_of_le_of_card_ge hs.le h))
  rw [Nat.card_zpowers, h4, ← relIndex_ker, QuotientGroup.ker_mk'] at hh
  have hmul := E.relIndex_mul_card L
  rw [inf_eq_left.mpr hle, hL] at hmul
  have hd := card_dvd_of_le hle
  rw [hL] at hd
  have := Nat.mul_le_mul_right (Nat.card E) (show 5 ≤ E.relIndex L from hh)
  have hh' : ∀ n < 13, n ∣ 64 → n ≤ 8 := by decide
  exact hh' _ (by omega) hd

end Paper60.SectionEight.ThirtyFiveAction
