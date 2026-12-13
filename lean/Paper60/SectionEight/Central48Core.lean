import Paper60.SectionEight.Central48Group

/-! # The two involutions and the core of the modular subgroup

If both involutions lie in the core their two conjugacy classes exhaust six
of its seven nonidentity elements. The remaining element must be central.
If one lies outside the core, the centralizer of the core contains a Sylow
3-subgroup, which is necessarily normal in the full group.
-/

namespace Paper60.SectionEight.Central48

open Subgroup

variable {G : Type*} [Group G] [Finite G] {M : Subgroup G} {d e : G}

omit [Finite G] in
private theorem class_subset {K : Subgroup G} [hK : K.Normal] (hd : d ∈ K) :
    conjugatesOf d ⊆ K := by
  intro x hx
  obtain ⟨g, rfl⟩ := isConj_iff.mp hx
  exact hK.conj_mem _ hd _

/-- If the core contains both deck involutions, every element of the core
outside their conjugacy classes is central in the full group. -/
theorem central_of_not_conj (hG : Nat.card G = 48) (hM : Nat.card M = 16)
    (hK : Nat.card M.normalCore = 8) (hd : d ∈ M.normalCore) (he : e ∈ M.normalCore)
    (hdc : centralizer {d} = M) (hec : centralizer {e} = M) (hne : ¬ IsConj d e)
    {x : G} (hx : x ∈ M.normalCore) (hxd : ¬ IsConj d x) (hxe : ¬ IsConj e x) :
    x ∈ center G := by
  have hi : M.index = 3 := by rw [M.index_eq_card_div, hG, hM]
  have hcard : ∀ a : G, centralizer {a} = M → (conjugatesOf a).ncard = 3 :=
    fun a ha => by rw [← index_centralizer_eq_ncard, ha, hi]
  have h1 : ∀ a : G, centralizer {a} = M → 1 ∉ conjugatesOf a := by
    intro a ha h
    obtain rfl := isConj_one_left.mp h
    have hc : centralizer {(1 : G)} = ⊤ := by
      ext y
      simp [mem_centralizer_singleton_iff]
    rw [hc] at ha
    rw [← ha, index_top] at hi
    contradiction
  let S := conjugatesOf d ∪ conjugatesOf e
  have hS : S ⊆ M.normalCore := Set.union_subset (class_subset hd) (class_subset he)
  have hc : S.ncard = 6 := by
    have hdis : Disjoint (conjugatesOf d) (conjugatesOf e) :=
      Set.disjoint_left.mpr fun _ hd' he' => hne (IsConj.trans hd' (IsConj.symm he'))
    unfold S
    rw [Set.ncard_union_eq hdis, hcard _ hdc, hcard _ hec]
  by_cases hx1 : x = 1
  · rw [hx1]; exact one_mem _
  have hxS : x ∉ S := fun h => h.elim hxd hxe
  have h1S : 1 ∉ S := fun h => h.elim (h1 d hdc) (h1 e hec)
  have heq : insert x (insert 1 S) = (M.normalCore : Set G) := by
    refine Set.eq_of_subset_of_ncard_le (Set.insert_subset hx (Set.insert_subset
      M.normalCore.one_mem hS)) ?_
    have hcx : x ∉ insert 1 S := by simp [hx1, hxS]
    rw [Set.ncard_insert_of_notMem hcx, Set.ncard_insert_of_notMem h1S, hc,
      ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, hK]
  refine mem_center_iff.mpr fun g => ?_
  have hconj : IsConj x (g * x * g⁻¹) := isConj_iff.mpr ⟨g, rfl⟩
  have hmem := class_subset hx hconj
  rw [← heq, Set.mem_insert_iff, Set.mem_insert_iff] at hmem
  rcases hmem with h | h | h
  · exact mul_inv_eq_iff_eq_mul.mp h
  · rw [h] at hconj
    exact (hx1 (isConj_one_left.mp hconj)).elim
  · exact (h.elim (fun h => hxd (IsConj.trans h hconj.symm))
      (fun h => hxe (IsConj.trans h hconj.symm))).elim

/-- An element outside the core centralizing it forces a unique Sylow 3-subgroup. -/
theorem unique_three (hG : Nat.card G = 48) (hM : Nat.card M = 16)
    (hK : Nat.card M.normalCore = 8) (hd : d ∉ M.normalCore)
    (hdc : centralizer {d} = M) : Nat.card (Sylow 3 G) = 1 := by
  let K := M.normalCore
  let C := centralizer (K : Set G)
  have h3 : 3 ∣ Nat.card C := by
    by_contra h3
    have hdvd := C.card_subgroup_dvd_card
    rw [hG] at hdvd
    have hp : IsPGroup 2 C := IsPGroup.of_card_dvd_pow (n := 4)
      ((Nat.coprime_comm.mp ((Nat.prime_three.coprime_iff_not_dvd).mpr h3)).dvd_of_dvd_mul_left
        (show Nat.card C ∣ 3 * 2 ^ 4 from hdvd))
    let S := Sylow.ofCard (p := 2) M (by rw [hM, hG]; decide +kernel)
    have hle : C ≤ M := hp.le_sylow_of_normal S
    apply hd (normal_le_normalCore.mpr hle ?_)
    intro x hx
    exact (mem_centralizer_singleton_iff.mp
      (hdc.symm ▸ M.normalCore_le hx : x ∈ centralizer {d})).eq
  obtain ⟨u, hu⟩ := exists_prime_orderOf_dvd_card' 3 h3
  have hu' : orderOf (u : G) = 3 := (orderOf_coe u).trans hu
  let P := Sylow.ofCard (p := 3) (zpowers (u : G))
    (by rw [Nat.card_zpowers, hu', hG]; decide +kernel)
  have hle : K ≤ normalizer (P : Set G) := by
    refine le_trans ?_ (centralizer_le_normalizer _)
    intro x hx y hy
    obtain ⟨i, rfl⟩ := mem_zpowers_iff.mp (show y ∈ zpowers (u : G) from hy)
    exact (Commute.symm (show Commute x (u : G) from u.property x hx)).zpow_left i
  have hdvd := card_dvd_of_le hle
  have hdvd' := card_dvd_of_le (le_normalizer (H := P.toSubgroup))
  have hi := (normalizer (P : Set G)).index_mul_card
  have hP : Nat.card P = 3 := (Nat.card_zpowers _).trans hu'
  rw [show Nat.card K = 8 from hK] at hdvd
  rw [hP] at hdvd'
  change 3 ∣ Nat.card (normalizer (P : Set G)) at hdvd'
  rw [hG, ← P.card_eq_index_normalizer] at hi
  have hpos := Nat.card_pos (α := normalizer (P : Set G))
  have hle' : 24 ≤ Nat.card (normalizer (P : Set G)) := by omega
  have hbound := Nat.mul_le_mul_left (Nat.card (Sylow 3 G)) hle'
  have hmod : Nat.card (Sylow 3 G) % 3 = 1 := card_sylow_modEq_one 3 G
  omega

/-- For noncommuting modular elements `a,b`, at least one of `a,b,ab` belongs
to the core. If none can be conjugate to a deck involution, the Sylow
3-subgroup is unique. -/
theorem unique_three_of_noncommuting (hG : Nat.card G = 48) (hM : Nat.card M = 16)
    (hn : normalizer (M : Set G) = M)
    (hdc : centralizer {d} = M) (hec : centralizer {e} = M) (hne : ¬ IsConj d e)
    {a b : G} (ha : a ∈ M) (hb : b ∈ M) (hab : a * b ≠ b * a)
    (ha' : ¬ IsConj d a ∧ ¬ IsConj e a) (hb' : ¬ IsConj d b ∧ ¬ IsConj e b)
    (hab' : ¬ IsConj d (a * b) ∧ ¬ IsConj e (a * b)) :
    Nat.card (Sylow 3 G) = 1 := by
  have hK := (coset_action M hG hM hn).2.2
  by_cases hd : d ∈ M.normalCore
  · by_cases he : e ∈ M.normalCore
    · have hcent := @central_of_not_conj G _ _ M d e hG hM hK hd he hdc hec hne
      exfalso
      apply hab
      by_cases haK : a ∈ M.normalCore
      · exact (mem_center_iff.mp (hcent haK ha'.1 ha'.2) b).symm
      by_cases hbK : b ∈ M.normalCore
      · exact mem_center_iff.mp (hcent hbK hb'.1 hb'.2) a
      have hi : (M.normalCore.subgroupOf M).index = 2 := by
        change M.normalCore.relIndex M = 2
        have h := M.normalCore.relIndex_mul_card M
        rw [inf_eq_left.mpr M.normalCore_le, hM, hK] at h
        omega
      have hmul : a * b ∈ M.normalCore :=
        (mul_mem_iff_of_index_two hi (a := ⟨a, ha⟩) (b := ⟨b, hb⟩)).mpr
          (iff_of_false haK hbK)
      have hcomm := mem_center_iff.mp (hcent hmul hab'.1 hab'.2) a
      rw [mul_assoc] at hcomm
      exact mul_left_cancel hcomm
    · exact unique_three hG hM hK he hec
  · exact unique_three hG hM hK hd hdc

end Paper60.SectionEight.Central48
