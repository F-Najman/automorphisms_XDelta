import Paper60.Row32.Klein
import Paper60.Row32.Model
import Mathlib.GroupTheory.Perm.Cycle.Type

/-! # The central involution and the orbit of the cusp

The modular subgroup has index at most six. Hence the fourth power of
the rotation lies in its core. Any distinct conjugate would give three
conjugate involutions in a Klein group, each fixing at least eight points.
The resulting centrality and the triangle formula restrict the remaining
orders to 64 and 96.
-/

namespace Paper60.Row32

open NearHurwitzWork NearHurwitzWork.L32
open TauCeti TauCeti.RiemannSurface MeromorphicFunction
open Subgroup MulAction SectionEight

scoped instance instAction : MulAction A X32 where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

theorem cyclic_stab (x : X32) : IsCyclic (stabilizer A x) :=
  DiamondStabilizer.cyclic_of_fixed _ x (fun _ h => h)

/-- The order-four cusp generator has no larger cyclic overgroup in G. -/
theorem modular_orbit {x : X32} (hx : c x = x) : (orbit G x).ncard = 8 := by
  let S := stabilizer G x
  have hc : c ∈ stabilizer A x := hx
  let : IsCyclic S := by
    let := cyclic_stab x
    let j : S →* stabilizer A x :=
      (G.subtype.comp S.subtype).codRestrict _ (fun a => a.property)
    apply isCyclic_of_injective j
    intro b d h
    have hh := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext hh)
  obtain ⟨a, ha⟩ := IsCyclic.exists_ofOrder_eq_natCard (α := S)
  have hc' : (⟨c, c_mem⟩ : G) ∈ S := hx
  have hd := S.orderOf_dvd_natCard hc'
  rw [← orderOf_coe, c_order] at hd
  have hh : Commute (a.val : A) c := by
    let := cyclic_stab x
    exact congrArg Subtype.val (IsMulCommutative.is_comm.comm
      (⟨a.val, a.property⟩ : stabilizer A x) ⟨c, hc⟩)
  have he := orderOf_dvd_of_pow_eq_one (centralizer_exponent a.val.property hh)
  rw [orderOf_coe, orderOf_coe, ha] at he
  have hcard : Nat.card (stabilizer G x) = 4 := Nat.dvd_antisymm he hd
  have h := Nat.card_congr (orbitProdStabilizerEquivGroup G x)
  rw [Nat.card_prod, hcard, card_G, Nat.card_coe_set_eq] at h
  omega

theorem z_fixed {x : X32} (hx : c x = x) : z x = x := by
  rw [← c_sq, sq, Diffeomorph.mul_apply, hx, hx]

theorem eight_fixed : 8 ≤ {x : X32 | z x = x}.ncard := by
  obtain ⟨x, hx⟩ := c_fixed
  rw [← modular_orbit hx]
  apply Set.ncard_le_ncard _ (Central48.order_two_count k32_genus _ z_order).2
  rintro _ ⟨g, rfl⟩
  change (z * (g : A)) x = g.val x
  rw [← (z_comm g.property).eq, Diffeomorph.mul_apply, z_fixed hx]

private theorem conjugate_count {d : A} (hd : orderOf d = 2)
    (h : 8 ≤ {x : X32 | d x = x}.ncard) (g : A) :
    8 ≤ {x : X32 | (g * d * g⁻¹) x = x}.ncard := by
  have ho : orderOf (g * d * g⁻¹) = 2 := ((MulAut.conj g).orderOf_eq d).trans hd
  apply h.trans
  rw [← Set.ncard_image_of_injective _ g.injective]
  apply Set.ncard_le_ncard _ (Central48.order_two_count k32_genus _ ho).2
  rintro _ ⟨x, hx, rfl⟩
  change (g * d * g⁻¹ * g) x = g x
  rw [inv_mul_cancel_right, Diffeomorph.mul_apply, show d x = x from hx]

/-- Every cycle of the order-eight rotation on the modular cosets has
length 1, 2 or 4. -/
private theorem z_core : z ∈ G.normalCore := by
  classical
  open Equiv.Perm in
    let Y := A ⧸ G
    let : Fintype Y := Fintype.ofFinite Y
    let F := MulAction.toPermHom A Y
    have hc : Fintype.card Y ≤ 6 := by
      have h := G.index_mul_card
      rw [card_G] at h
      change G.index * 32 = Nat.card A at h
      have hm := card_aut_mem
      change Nat.card A ∈ _ at hm
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rw [← Nat.card_eq_fintype_card, ← G.index_eq_card]
      omega
    rw [normalCore_eq_ker, MonoidHom.mem_ker, z, map_pow]
    change F r ^ 4 = 1
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
    intro m hm
    have hu := (Multiset.le_sum_of_mem hm).trans ((sum_cycleType_le (F r)).trans hc)
    have hl := two_le_of_mem_cycleType hm
    have hd := (dvd_of_mem_cycleType hm).trans ((orderOf_map_dvd F r).trans order_r.dvd)
    interval_cases m <;> first | decide | contradiction

/-- The central involution of the modular group is central in the full group. -/
theorem z_central : z ∈ center A := by
  apply mem_center_iff.mpr
  intro g
  apply mul_inv_eq_iff_eq_mul.mp
  by_contra hne
  let y := g * z * g⁻¹
  have hy : y ∈ G := G.normalCore_le (Normal.conj_mem _ z_core g)
  have ho : orderOf y = 2 := ((MulAut.conj g).orderOf_eq z).trans z_order
  obtain ⟨b, hb⟩ := conj_partner hy ho hne
  have hy' := conjugate_count z_order eight_fixed g
  exact no_klein k32_genus z_order ho (Ne.symm hne) (z_comm hy).symm eight_fixed hy'
    (by rw [← hb]; exact conjugate_count ho hy' b)

theorem small_orbit {x : X32} (hx : c x = x) : (orbit A x).ncard ≤ 12 := by
  obtain ⟨h, hf⟩ := Central48.order_two_count k32_genus _ z_order
  rw [Nat.card_coe_set_eq] at h
  refine (Set.ncard_le_ncard ?_ hf).trans h
  rintro _ ⟨g, rfl⟩
  change (z * g) x = g x
  rw [← mem_center_iff.mp z_central g, Diffeomorph.mul_apply, z_fixed hx]

private theorem signature {n a b m : ℕ}
    (hn : n = 64 ∨ n = 96 ∨ n = 160 ∨ n = 192)
    (ha : 2 ≤ a ∧ a ∣ n) (hb : 2 ≤ b ∧ b ∣ n) (hm : m ∣ n)
    (hs : n / m ≤ 12) (hsum : n / a + n / b + n / m + 8 = n) :
    n = 64 ∧ m = 8 ∨ n = 96 ∧ m = 12 := by
  have lengths (u : ℕ) (hu : 2 ≤ u ∧ u ∣ n) :
      2 * (n / u) = n ∨ 3 * (n / u) = n ∨ 4 * (n / u) = n ∨
      5 * (n / u) = n ∨ 6 * (n / u) ≤ n := by
    rcases (show u = 2 ∨ u = 3 ∨ u = 4 ∨ u = 5 ∨ 6 ≤ u by omega) with rfl | rfl | rfl | rfl | h
    · exact .inl (Nat.mul_div_cancel' hu.2)
    · exact .inr (.inl (Nat.mul_div_cancel' hu.2))
    · exact .inr (.inr (.inl (Nat.mul_div_cancel' hu.2)))
    · exact .inr (.inr (.inr (.inl (Nat.mul_div_cancel' hu.2))))
    · have h₆ := (Nat.mul_le_mul_right _ h).trans_eq (Nat.mul_div_cancel' hu.2)
      exact .inr (.inr (.inr (.inr h₆)))
  have ht : (n = 64 ∨ n = 96) ∧ n / m = 8 := by
    have ha' := lengths a ha
    have hb' := lengths b hb
    have h₀ : 0 ≤ n / m := Nat.zero_le _
    omega
  have hmul := Nat.div_mul_cancel hm
  rw [ht.2] at hmul
  omega

/-- The possible full group orders and corresponding orders at the fixed cusp. -/
theorem remaining {x : X32} (hx : c x = x) (hne : Nat.card A ≠ 32) :
    Nat.card A = 64 ∧ Nat.card (stabilizer A x) = 8 ∨
    Nat.card A = 96 ∧ Nat.card (stabilizer A x) = 12 := by
  have h := card_aut_mem
  change Nat.card A ∈ _ at h
  simp only [Finset.mem_insert, Finset.mem_singleton] at h
  let D := (⊤ : Subgroup (K32 ≃ₐ[ℂ] K32))
  let m := Place.ramificationIdx (IntermediateField.fixedField D) (place x)
  have hstab : Nat.card (stabilizer A x) = m := by
    rw [show m = _ from (PlaceStab.card_stabilizer_eq_ramificationIdx D (place x)).symm]
    exact Nat.card_congr (Equiv.subtypeEquiv (autGal (X := X32)).toEquiv
      fun u ↦ (autGal_mem_stabilizer_iff u x).symm)
  rw [hstab]
  have ho := Nat.card_congr (orbitProdStabilizerEquivGroup A x)
  rw [Nat.card_prod, hstab, Nat.card_coe_set_eq] at ho
  have hm : 1 < m := by
    have hd := PlaceStab.dvd_ramificationIdx_of_fixed c x hx
    rw [c_order] at hd
    exact lt_of_lt_of_le (by decide : 1 < 4)
      (Nat.le_of_dvd (Place.ramificationIdx_pos (IntermediateField.fixedField D) (place x)) hd)
  have hs : Nat.card A / m ≤ 12 := by
    rw [← ho, Nat.mul_div_cancel _ (by omega : 0 < m)]
    exact small_orbit hx
  obtain ⟨γ, e, he, hmem, hr⟩ := PlaceStab.exists_branch_data (X := X32) ⊤
  have hc : Nat.card (⊤ : Subgroup (K32 ≃ₐ[ℂ] K32)) = Nat.card A := by
    rw [Subgroup.card_top, ← card_aut_eq_card_fieldAut]
  rw [hc] at he hr
  rw [two_genus_sub_two] at hr
  have hme : m ∈ e := hmem (place x) hm
  obtain ⟨-, a, b, d, heq, hsum⟩ := three_of_branch (K := 8) he (by omega)
    (by decide) (by omega) hr
  have ha := he a (by rw [heq]; simp)
  have hb := he b (by rw [heq]; simp)
  have hd := he d (by rw [heq]; simp)
  have hm' := (he m hme).2
  have hn : Nat.card A = 64 ∨ Nat.card A = 96 ∨ Nat.card A = 160 ∨ Nat.card A = 192 := by omega
  rw [heq] at hme
  simp only [Multiset.insert_eq_cons, Multiset.mem_cons, Multiset.mem_singleton] at hme
  rcases hme with hme | hme | hme
  · rw [← hme] at hsum
    exact signature hn hb hd hm' hs (by omega)
  · rw [← hme] at hsum
    exact signature hn ha hd hm' hs (by omega)
  · rw [← hme] at hsum
    exact signature hn ha hb hm' hs hsum

end Paper60.Row32
