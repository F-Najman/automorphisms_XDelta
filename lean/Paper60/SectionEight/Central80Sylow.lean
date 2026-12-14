import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # The number of Sylow subgroups in the candidate orders 80 and 144 -/

namespace Paper60.SectionEight.Central80

open Subgroup

/-- If a cyclic Sylow subgroup of odd order and index 16 has 16 conjugates,
Burnside transfer gives a normal subgroup of order 16. -/
theorem sylow_count_of_center {A : Type*} [Group A] [Finite A] {p m : ℕ} [Fact p.Prime]
    (M : Subgroup A) (hM : Nat.card M = 16)
    (hn : M.Normal → ∃ z ∈ center A, orderOf z = 2)
    (hA : Nat.card A = 16 * m) (hm : 1 < m) (hc : Nat.Coprime 16 m)
    (hpow : p ^ (Nat.card A).factorization p = m) (u : A) (hu : orderOf u = m) :
    Nat.card (Sylow p A) ∣ 16 ∧ Nat.card (Sylow p A) ≠ 16 := by
  let P := Sylow.ofCard (p := p) (zpowers u) (by rw [Nat.card_zpowers, hu, hpow])
  have hP : Nat.card P = m := (Nat.card_zpowers u).trans hu
  have hi : P.index = 16 := by
    have := P.toSubgroup.index_mul_card
    rw [hP, hA] at this
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) this
  refine ⟨P.card_dvd_index.trans hi.dvd, ?_⟩
  intro h16
  have hN : normalizer (P : Set A) = P := by
    have hni := P.card_eq_index_normalizer.symm.trans h16
    have hsize := (normalizer (P : Set A)).index_mul_card
    rw [hni, hA] at hsize
    symm
    apply eq_of_le_of_card_ge le_normalizer
    rw [hP]
    change Nat.card (normalizer (P : Set A)) ≤ m
    omega
  have hcent : normalizer (P : Set A) ≤ centralizer (P : Set A) := by
    rw [hN]
    have : IsCyclic P := inferInstanceAs (IsCyclic (zpowers u))
    have : IsMulCommutative (P : Subgroup A) := this.isMulCommutative
    exact le_centralizer _
  let f := MonoidHom.transferSylow P hcent
  have hk : Nat.card f.ker = 16 :=
    (MonoidHom.ker_transferSylow_isComplement' P hcent).index_eq_card.symm.trans hi
  have hle : M ≤ f.ker := by
    intro x hx
    have hx16 := (M.orderOf_dvd_natCard hx).trans hM.dvd
    have hd := (orderOf_map_dvd f x).trans hx16
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one ((Nat.dvd_gcd hd ((orderOf_dvd_natCard (f x)).trans hP.dvd)).trans
        hc.gcd_eq_one.dvd))
  have he := eq_of_le_of_card_ge hle (by rw [hk, hM])
  obtain ⟨z,hz,h2⟩ := hn (he.symm ▸ (inferInstance : f.ker.Normal))
  have hzP := center_le_normalizer (P : Set A) hz
  rw [hN] at hzP
  have hd := P.toSubgroup.orderOf_dvd_natCard hzP
  rw [h2, hP] at hd
  have hd' := Nat.dvd_gcd (by decide : 2 ∣ 16) hd
  rw [hc.gcd_eq_one] at hd'
  contradiction

/-- The self-normalizing case used at level 24. -/
theorem sylow_count {A : Type*} [Group A] [Finite A] {p m : ℕ} [Fact p.Prime]
    (M : Subgroup A) (hM : Nat.card M = 16) (hn : normalizer (M : Set A) = M)
    (hA : Nat.card A = 16 * m) (hm : 1 < m) (hc : Nat.Coprime 16 m)
    (hpow : p ^ (Nat.card A).factorization p = m) (u : A) (hu : orderOf u = m) :
    Nat.card (Sylow p A) ∣ 16 ∧ Nat.card (Sylow p A) ≠ 16 := by
  apply sylow_count_of_center M hM _ hA hm hc hpow u hu
  intro h
  rw [normalizer_eq_top] at hn
  have hh := congrArg Nat.card (congrArg (fun S : Subgroup A => ↥S) hn)
  rw [card_top, hM, hA] at hh
  omega

end Paper60.SectionEight.Central80
