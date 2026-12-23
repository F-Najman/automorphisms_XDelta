import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic

/-! # Transfer with a central involution

For an odd cyclic Sylow subgroup of index 32 with 16 conjugates,
the central involution accounts for the whole normalizer modulo the
Sylow subgroup. Transfer then forces any subgroup of order 32 to be normal.
-/

namespace Paper60.SectionEight.ThirtyTransfer

open Subgroup

theorem normal_of_sixteen {A : Type*} [Group A] [Finite A] {m p : ℕ} [Fact p.Prime]
    (M : Subgroup A) (hM : Nat.card M = 32) (hc : Nat.card A = 32 * m)
    (hm : Nat.Coprime 32 m) (hm' : Nat.Coprime 2 m) (hpos : 1 < m)
    (hpow : p ^ (Nat.card A).factorization p = m) (u : A) (hu : orderOf u = m)
    (z : A) (hz : orderOf z = 2) (hcen : ∀ a, Commute z a)
    (hs : Nat.card (Sylow p A) = 16) : M.Normal := by
  let P := Sylow.ofCard (p := p) (zpowers u) (by rw [Nat.card_zpowers, hu, hpow])
  have hP : Nat.card P = m := (Nat.card_zpowers u).trans hu
  have hi : P.index = 32 := by
    have := P.toSubgroup.index_mul_card
    rw [hP, hc] at this
    exact Nat.eq_of_mul_eq_mul_right (by omega : 0 < m) this
  have hN : Nat.card (normalizer (P : Set A)) = 2 * m := by
    have h := (normalizer (P : Set A)).index_mul_card
    rw [← P.card_eq_index_normalizer, hs, hc] at h
    omega
  have hcent : normalizer (P : Set A) ≤ centralizer (P : Set A) := by
    have hzu : z * u ∈ centralizer (P : Set A) := by
      apply mul_mem
      · exact fun a _ => (hcen a).symm.eq
      · have hv : zpowers u ≤ centralizer {u} :=
          zpowers_le.mpr (mem_centralizer_singleton_iff.mpr (Commute.refl u))
        intro a ha
        exact (mem_centralizer_singleton_iff.mp (hv ha)).eq
    have hle : zpowers (z * u) ≤ centralizer (P : Set A) := zpowers_le.mpr hzu
    have he : zpowers (z * u) = normalizer (P : Set A) := by
      apply eq_of_le_of_card_ge (hle.trans (centralizer_le_normalizer _))
      rw [hN, Nat.card_zpowers, (hcen u).orderOf_mul_eq_mul_orderOf_of_coprime
        (by rw [hz, hu]; exact hm'), hz, hu]
    exact he ▸ hle
  let f := MonoidHom.transferSylow P hcent
  have hk : Nat.card f.ker = 32 :=
    (MonoidHom.ker_transferSylow_isComplement' P hcent).index_eq_card.symm.trans hi
  have hle : M ≤ f.ker := by
    intro x hx
    have hd := (orderOf_map_dvd f x).trans ((M.orderOf_dvd_natCard hx).trans hM.dvd)
    exact orderOf_eq_one_iff.mp
      (Nat.eq_one_of_dvd_one ((Nat.dvd_gcd hd ((orderOf_dvd_natCard (f x)).trans hP.dvd)).trans
        hm.gcd_eq_one.dvd))
  rw [eq_of_le_of_card_ge hle (by rw [hk, hM])]
  infer_instance

end Paper60.SectionEight.ThirtyTransfer
