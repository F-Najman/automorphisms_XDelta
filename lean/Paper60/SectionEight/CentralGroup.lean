import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.Transfer
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases

/-! # A group-theoretic obstruction for the double cover at level 21

If an element `t` of order four has square with centralizer of order 24,
then the group has no subgroup of order 16. In order 72 we also rule out
the cyclic stabilizer of order 18 required by the branch data. -/

namespace Paper60.SectionEight.CentralGroup

open Subgroup

variable {G : Type*} [Group G] [Finite G] {t : G}

/-- In a group of order eight the squares of all elements of order four coincide. -/
private theorem square_eq (Q : Subgroup G) (hQ : Nat.card Q = 8)
    (ht : orderOf t = 4) (htQ : t ∈ Q) {v : G} (hv : orderOf v = 4) (hvQ : v ∈ Q) :
    v ^ 2 = t ^ 2 := by
  classical
  have hle := zpowers_le.mpr htQ
  have hi : ((zpowers t).subgroupOf Q).index = 2 := by
    change (zpowers t).relIndex Q = 2
    have := (zpowers t).relIndex_mul_card Q
    rw [inf_eq_left.mpr hle, Nat.card_zpowers, ht, hQ] at this
    omega
  have : ((zpowers t).subgroupOf Q).Normal := normal_of_index_eq_two hi
  have hm := ((zpowers t).subgroupOf Q).pow_index_mem ⟨v, hvQ⟩
  rw [hi] at hm
  have hv2 : v ^ 2 ∈ zpowers t := hm
  rw [(isOfFinOrder_of_finite t).mem_zpowers_iff_mem_range_orderOf, ht] at hv2
  obtain ⟨i, hi', he⟩ := Finset.mem_image.mp hv2
  have ho : orderOf (t ^ i) = 2 := by rw [he, orderOf_pow, hv]; decide
  rw [orderOf_pow, ht] at ho
  have hlt : i < 4 := Finset.mem_range.mp hi'
  interval_cases i <;> first | exact he.symm | exact absurd ho (by decide)

private theorem normalizer_le_centralizer_sq (Q : Subgroup G)
    (hQ : Nat.card Q = 8) (ht : orderOf t = 4) (htQ : t ∈ Q) :
    normalizer (Q : Set G) ≤ centralizer {t ^ 2} := by
  intro g hg
  have he := square_eq Q hQ ht htQ ((MulAut.conj g).orderOf_eq t |>.trans ht)
    ((mem_normalizer_iff.mp hg t).mp htQ)
  rw [← map_pow, MulAut.conj_apply, mul_inv_eq_iff_eq_mul] at he
  exact mem_centralizer_singleton_iff.mpr he

/-- An order-eight subgroup containing `t` has normalizer in the centralizer of its
square. A larger 2-part would force its normalizer to have order divisible by 16. -/
theorem not_sixteen_dvd (ht : orderOf t = 4) (hc : Nat.card (centralizer {t ^ 2}) = 24) :
    ¬ 16 ∣ Nat.card G := by
  intro h16
  obtain ⟨Q, hQ, hle⟩ := Sylow.exists_subgroup_card_pow_succ (p := 2) (n := 2)
    ((show 2 ^ (2 + 1) ∣ 16 by decide).trans h16)
    (H := zpowers t) (by rw [Nat.card_zpowers, ht]; decide)
  have h := (Sylow.prime_pow_dvd_card_normalizer (p := 2) (n := 3) h16 hQ).trans
    (card_dvd_of_le (normalizer_le_centralizer_sq Q hQ ht (zpowers_le.mp hle)))
  rw [hc] at h
  exact absurd h (by decide)

/-- A cyclic subgroup of order 18 in a group of order 72 would give a Sylow 3-subgroup
of order 9. If normal, the square of `t` centralizes it. Otherwise its normalizer is
cyclic and transfer gives a normal subgroup of order 8 containing `t`. -/
theorem no_eighteen (ht : orderOf t = 4) (hc : Nat.card (centralizer {t ^ 2}) = 24)
    (hG : Nat.card G = 72) (s : G) (hs : orderOf s = 18) : False := by
  let C := zpowers (s ^ 2)
  have hC : Nat.card C = 9 := by rw [Nat.card_zpowers, orderOf_pow, hs]; decide
  let P := Sylow.ofCard (p := 3) C (by rw [hC, hG]; decide +kernel)
  let N := normalizer (C : Set G)
  have hi : N.index * Nat.card N = 72 := N.index_mul_card.trans hG
  have hcent : zpowers s ≤ centralizer (C : Set G) := by
    apply zpowers_le.mpr
    intro y hy
    obtain ⟨n, rfl⟩ := mem_zpowers_iff.mp (show y ∈ zpowers (s ^ 2) from hy)
    exact ((Commute.refl s).pow_left 2).zpow_left n
  have hle : zpowers s ≤ N := hcent.trans (centralizer_le_normalizer _)
  have h18 := card_dvd_of_le hle
  rw [Nat.card_zpowers, hs] at h18
  have hi4 : N.index ∣ 4 := by
    obtain ⟨m, hm⟩ := h18
    exact ⟨m, by rw [hm, mul_left_comm] at hi; omega⟩
  have hmod : N.index % 3 = 1 := by
    change (normalizer (P : Set G)).index % 3 = 1
    rw [← P.card_eq_index_normalizer]
    exact card_sylow_modEq_one 3 G
  have hcases : N.index = 1 ∨ N.index = 4 := by
    have hi' := Nat.le_of_dvd (by decide : 0 < 4) hi4
    omega
  rcases hcases with h1 | h4
  · have htN : t ∈ N := by rw [index_eq_one.mp h1]; exact mem_top _
    let v : normalizer (C : Set G) := ⟨t, htN⟩
    have hv : orderOf v = 4 := (orderOf_coe v).symm.trans ht
    have hact := orderOf_dvd_natCard (C.normalizerMonoidHom v)
    rw [IsCyclic.card_mulAut, hC] at hact
    have h2 : orderOf (C.normalizerMonoidHom v) ∣ 2 :=
      Nat.dvd_gcd ((orderOf_map_dvd C.normalizerMonoidHom v).trans hv.dvd) hact
    have hker : v ^ 2 ∈ C.normalizerMonoidHom.ker := by
      rw [MonoidHom.mem_ker, map_pow, ← orderOf_dvd_iff_pow_eq_one]
      exact h2
    rw [normalizerMonoidHom_ker] at hker
    have hcomm : t ^ 2 ∈ centralizer (C : Set G) := hker
    have hsub : C ≤ centralizer {t ^ 2} :=
      fun x hx ↦ mem_centralizer_singleton_iff.mpr (hcomm x hx)
    have hd := card_dvd_of_le hsub
    rw [hC, hc] at hd
    exact absurd hd (by decide)
  · have hN : N = zpowers s := by
      apply (eq_of_le_of_card_ge hle _).symm
      rw [Nat.card_zpowers, hs]
      rw [h4] at hi
      omega
    have hPC : normalizer (P : Set G) ≤ centralizer (P : Set G) := by
      change N ≤ centralizer (C : Set G)
      rwa [hN]
    let f := MonoidHom.transferSylow P hPC
    have hf : C.index = Nat.card f.ker :=
      (MonoidHom.ker_transferSylow_isComplement' P hPC).index_eq_card
    have hk : Nat.card f.ker = 8 := by
      have hh := C.index_mul_card
      rw [hC, hG] at hh
      omega
    have hft : t ∈ f.ker := by
      have ho : orderOf (f t) ∣ 9 := (orderOf_dvd_natCard (f t)).trans hC.dvd
      exact orderOf_eq_one_iff.mp (Nat.eq_one_of_dvd_one
        (Nat.dvd_gcd ((orderOf_map_dvd f t).trans ht.dvd) ho))
    have htop : normalizer (f.ker : Set G) = ⊤ := normalizer_eq_top _
    have hsub := normalizer_le_centralizer_sq f.ker hk ht hft
    rw [htop, top_le_iff] at hsub
    rw [hsub, card_top, hG] at hc
    exact absurd hc (by decide)

end Paper60.SectionEight.CentralGroup
