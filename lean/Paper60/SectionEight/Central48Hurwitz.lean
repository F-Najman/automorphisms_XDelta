import Paper60.AutomorphismLiftingWork.PlaceStab
import Paper60.SectionEight.Central48Action

/-! # The Riemann–Hurwitz inputs for excluding order 48 in genus five

Use the cyclic groups of order two and three and the Klein four group of
deck transformations. In each action every nontrivial point stabilizer
is the same subgroup of prime order.
-/

namespace Paper60.SectionEight.Central48

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Subgroup MulAction
open scoped Manifold ContDiff

variable {X : Type}
  [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "FX" => MeromorphicFunction X
local notation "A" => (FX ≃ₐ[ℂ] FX)
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

local instance : MulAction B X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private theorem ram_stab (H : Subgroup B) [Finite H] (x : X) :
    Place.ramificationIdx (IntermediateField.fixedField (H.map autField.toMonoidHom)) (place x)
      = Nat.card (H ⊓ stabilizer B x : Subgroup B) := by
  let G := H.map autField.toMonoidHom
  have : Finite G := Finite.of_equiv H
    (H.equivMapOfInjective autField.toMonoidHom autField.injective).toEquiv
  have he : Nat.card {u : G // (place x).map (u : A) = place x} =
      Place.ramificationIdx (IntermediateField.fixedField G) (place x) := by
    rw [← card_stabilizer_eq_ramificationIdx G (place x)]
    symm
    refine Nat.card_congr (Equiv.subtypeEquiv (galEquiv G).toEquiv fun σ ↦ ?_)
    rw [MulAction.mem_stabilizer_iff, Place.smul_eq_map]
    change _ ↔ (place x).map ((galEquiv G σ : G) : A) = place x
    rw [coe_galEquiv]
  rw [← he]
  symm
  let e := (H.equivMapOfInjective autField.toMonoidHom autField.injective).toEquiv
  have h : Nat.card {u : H // u.val x = x} =
      Nat.card {u : G // (place x).map (u : A) = place x} :=
    Nat.card_congr (Equiv.subtypeEquiv e fun u => (place_map_autField_eq_iff u.val x).symm)
  rw [← h]
  exact Nat.card_congr
    { toFun := fun u => ⟨⟨u.val, u.property.1⟩, u.property.2⟩
      invFun := fun u => ⟨u.val.val, u.val.property, u.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }

/-- Riemann–Hurwitz when every nontrivial point stabilizer equals the same
prime-order cyclic subgroup. The quotient genus is that of the fixed field. -/
theorem hurwitz_fixed_field (H : Subgroup B) [Finite H]
    {u : B} (hu : u ∈ H) (hp : (orderOf u).Prime)
    (hfix : ∀ v ∈ H, ∀ x : X, v x = x → v ∈ zpowers u) :
    {x : X | u x = x}.Finite ∧ 2 * (genus ℂ FX : ℤ) - 2 =
      Nat.card H * (2 * (genus ℂ (IntermediateField.fixedField
        (H.map autField.toMonoidHom)) : ℤ) - 2) +
      (Nat.card {x : X | u x = x} : ℤ) * ((orderOf u : ℤ) - 1) := by
  classical
  let G := H.map autField.toMonoidHom
  have : Finite G := Finite.of_equiv H
    (H.equivMapOfInjective autField.toMonoidHom autField.injective).toEquiv
  let E := IntermediateField.fixedField G
  have hFE := fixedField_isFunctionField G
  let D := Divisor.tameDifferent ℂ FX hFE
  have : Finite (zpowers u) := Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hp.ne_zero)
  have hr (x : X) : Place.ramificationIdx E (place x) = if u x = x then orderOf u else 1 := by
    rw [ram_stab H x]
    let L := H ⊓ stabilizer B x
    have hl : L ≤ zpowers u := fun v hv => hfix v hv.1 x hv.2
    split_ifs with h
    · have hL : L = zpowers u := le_antisymm hl (zpowers_le.mpr ⟨hu, h⟩)
      change Nat.card L = _
      rw [hL, Nat.card_zpowers]
    · have hd := card_dvd_of_le hl
      rw [Nat.card_zpowers] at hd
      exact (Nat.dvd_prime hp |>.mp hd).resolve_right (fun he =>
        h (show u ∈ L from (eq_of_le_of_card_ge hl (by rw [Nat.card_zpowers, he])).symm ▸
          mem_zpowers u).2)
  have hs : (D.support : Set (Place ℂ FX)) = place '' {x : X | u x = x} := by
    ext P
    obtain ⟨x, rfl⟩ := place_surjective P
    rw [Finset.mem_coe, Finsupp.mem_support_iff, show D (place x) = _ from
      Divisor.coeff_tameDifferent ℂ FX hFE (place x), hr, place_injective.mem_set_image,
      Set.mem_ofPred_eq]
    split_ifs with h <;> simp [h]
    have := hp.two_le
    omega
  have hf : {x : X | u x = x}.Finite := Set.Finite.of_finite_image
    (by rw [← hs]; exact D.support.finite_toSet) place_injective.injOn
  have hc : D.support.card = Nat.card {x : X | u x = x} := by
    rw [← Set.ncard_coe_finset, hs, Set.ncard_image_of_injective _ place_injective,
      Nat.card_coe_set_eq]
  have hdeg : Divisor.degree D = D.support.card * ((orderOf u : ℤ) - 1) := by
    rw [Divisor.degree_eq_sum_support, ← nsmul_eq_mul, ← Finset.sum_const]
    apply Finset.sum_congr rfl
    intro P hP
    obtain ⟨x, hx, rfl⟩ := hs ▸ (show P ∈ (D.support : Set (Place ℂ FX)) from hP)
    rw [show D (place x) = _ from Divisor.coeff_tameDifferent ℂ FX hFE (place x), hr,
      ite_eq_left (show u x = x from hx), place_degree_eq_one]
    simp
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE
    (MeromorphicFunction.isFunctionField (X := X))
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ E)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ FX)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ E P)
  rw [geometricDegree_eq_finrank, ← IsGaloisGroup.card_eq_finrank G E FX, hdeg, hc,
    show Nat.card G = Nat.card H from card_map_of_injective autField.injective] at hRH
  exact ⟨hf, hRH⟩

private theorem hurwitz (hg : genus ℂ FX = 5) (H : Subgroup B) [Finite H]
    {u : B} (hu : u ∈ H) (hp : (orderOf u).Prime)
    (hfix : ∀ v ∈ H, ∀ x : X, v x = x → v ∈ zpowers u) :
    {x : X | u x = x}.Finite ∧ ∃ γ : ℕ, (8 : ℤ) = Nat.card H * (2 * (γ : ℤ) - 2) +
      (Nat.card {x : X | u x = x} : ℤ) * ((orderOf u : ℤ) - 1) := by
  obtain ⟨hf, h⟩ := hurwitz_fixed_field H hu hp hfix
  rw [hg] at h
  exact ⟨hf, genus ℂ (IntermediateField.fixedField (H.map autField.toMonoidHom)), by simpa using h⟩

private theorem hurwitz_cyclic (hg : genus ℂ FX = 5) {u : B} (hp : (orderOf u).Prime) :
    {x : X | u x = x}.Finite ∧ ∃ γ : ℕ, (8 : ℤ) = orderOf u * (2 * (γ : ℤ) - 2) +
      (Nat.card {x : X | u x = x} : ℤ) * ((orderOf u : ℤ) - 1) := by
  have : Finite (zpowers u) :=
    Nat.finite_of_card_ne_zero (by rw [Nat.card_zpowers]; exact hp.ne_zero)
  simpa only [Nat.card_zpowers] using
    hurwitz hg (zpowers u) (mem_zpowers _) hp (fun _ hv _ _ => hv)

/-- In genus five an involution has finitely many fixed points, at most twelve. -/
theorem order_two_count (hg : genus ℂ FX = 5) (u : B) (hu : orderOf u = 2) :
    Nat.card {x : X | u x = x} ≤ 12 ∧ {x : X | u x = x}.Finite := by
  obtain ⟨hf, γ, hγ⟩ := hurwitz_cyclic hg (u := u) (by rw [hu]; decide)
  rw [hu] at hγ
  norm_num only [Nat.cast_ofNat] at hγ
  exact ⟨by omega, hf⟩

/-- In genus five an order-three automorphism fixes exactly `7 - 3γ` points,
where `γ` is the genus of the quotient. -/
theorem order_three_count (hg : genus ℂ FX = 5) (u : B) (hu : orderOf u = 3) :
    ∃ γ : ℕ, Nat.card {x : X | u x = x} + 3 * γ = 7 := by
  obtain ⟨_, γ, hγ⟩ := hurwitz_cyclic hg (u := u) (by rw [hu]; decide)
  rw [hu] at hγ
  norm_num only [Nat.cast_ofNat] at hγ
  exact ⟨γ, by omega⟩

/-- Two distinct commuting involutions generate the Klein four group. -/
private theorem klein {G : Type*} [Group G] {d e : G}
    (hd : orderOf d = 2) (he : orderOf e = 2) (hne : d ≠ e) (hde : Commute d e) :
    orderOf (d * e) = 2 ∧ ∃ H : Subgroup G, Nat.card H = 4 ∧
      (H : Set G) = {d * e, d, e, 1} := by
  have hd' := orderOf_eq_prime_iff.mp hd
  have he' := orderOf_eq_prime_iff.mp he
  have hm : d * e ∉ ({d, e, 1} : Set G) := mul_notMem_of_orderOf_eq_two hd he hne
  have hz : orderOf (d * e) = 2 := orderOf_eq_prime
    (by rw [hde.mul_pow, hd'.1, he'.1, one_mul]) (fun h => hm (by rw [h]; simp))
  have hdd : d * d = 1 := (sq d).symm.trans hd'.1
  have hee : e * e = 1 := (sq e).symm.trans he'.1
  have hzz : d * e * (d * e) = 1 := (sq (d * e)).symm.trans (orderOf_eq_prime_iff.mp hz).1
  have hzd : d * e * d = e := by rw [hde.eq, mul_assoc, hdd, mul_one]
  have hze : d * e * e = d := by rw [mul_assoc, hee, mul_one]
  have hdz : d * (d * e) = e := by rw [← mul_assoc, hdd, one_mul]
  have hez : e * (d * e) = d := by rw [← mul_assoc, ← hde.eq, hze]
  let H : Subgroup G :=
    { carrier := {d * e, d, e, 1}
      one_mem' := by simp
      inv_mem' := by
        rintro a (rfl | rfl | rfl | rfl) <;>
          simp [inv_eq_self_of_orderOf_eq_two hd, inv_eq_self_of_orderOf_eq_two he, ← hde.eq]
      mul_mem' := by
        rintro a b (rfl | rfl | rfl | rfl) (rfl | rfl | rfl | rfl) <;>
          simp [hdd, hee, hzz, hzd, hze, hdz, hez, ← hde.eq] }
  refine ⟨hz, H, ?_, rfl⟩
  change Nat.card ({d * e, d, e, 1} : Set G) = 4
  rw [Nat.card_coe_set_eq, Set.ncard_insert_of_notMem hm, Set.ncard_insert_of_notMem,
    Set.ncard_insert_of_notMem, Set.ncard_singleton] <;> simp [hne, hd'.2, he'.2]

/-- The product of two commuting, distinct, fixed-point-free involutions
in genus five has either zero or eight fixed points. Apply Riemann–Hurwitz
to the Klein four group, then to the group generated by the product. -/
theorem product_count (hg : genus ℂ FX = 5) {d e : B}
    (hd : orderOf d = 2) (he : orderOf e = 2) (hne : d ≠ e) (hde : Commute d e)
    (hdf : ∀ x : X, d x ≠ x) (hef : ∀ x : X, e x ≠ x) :
    8 ∣ Nat.card {x : X | (d * e) x = x} ∧ Nat.card {x : X | (d * e) x = x} ≤ 12 ∧
      {x : X | (d * e) x = x}.Finite := by
  obtain ⟨hz, H, hc, hH⟩ := klein hd he hne hde
  have : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have hp : (orderOf (d * e)).Prime := by rw [hz]; decide
  have hu : d * e ∈ H := by rw [← SetLike.mem_coe, hH]; simp
  have hs : ∀ v ∈ H, ∀ x : X, v x = x → v ∈ zpowers (d * e) := by
    intro v hv x hx
    rw [← SetLike.mem_coe, hH] at hv
    rcases hv with rfl | rfl | rfl | rfl
    · exact mem_zpowers _
    · exact (hdf x hx).elim
    · exact (hef x hx).elim
    · exact one_mem _
  obtain ⟨_, γ, hγ⟩ := hurwitz hg H hu hp hs
  rw [hc, hz] at hγ
  norm_num only [Nat.cast_ofNat] at hγ
  exact ⟨by omega, order_two_count hg _ hz⟩

/-- In genus five the two free involutions and the modular witnesses
suffice to rule out order 48. -/
theorem exclude (hg : genus ℂ FX = 5) {M : Subgroup B} (hM : Nat.card M = 16)
    (hn : normalizer (M : Set B) = M)
    {d e : B} (hdc : centralizer {d} = M) (hec : centralizer {e} = M) (hne : ¬ IsConj d e)
    (hd : orderOf d = 2) (he : orderOf e = 2)
    (hdf : ∀ x : X, d x ≠ x) (hef : ∀ x : X, e x ≠ x)
    {a b : B} (ha : a ∈ M) (hb : b ∈ M) (hab : a * b ≠ b * a)
    (ha2 : a ^ 2 ≠ 1) (hbf : ∃ x : X, b x = x) (habf : ∃ x : X, (a * b) x = x) :
    Nat.card B ≠ 48 := by
  have hde : Commute d e := by
    apply mem_centralizer_singleton_iff.mp
    rw [hec, ← hdc, mem_centralizer_singleton_iff]
    exact Commute.refl _
  obtain ⟨hz, hz', hzf⟩ := product_count hg hd he (fun h => hne (h ▸ IsConj.refl d)) hde hdf hef
  intro hcard
  have : Finite B := Nat.finite_of_card_ne_zero (by omega)
  exact exclude_of_fixed_counts (X := X) hM hn hdc hec hne hd he hdf hef ha hb hab
    ha2 hbf habf hz hz' hzf (order_three_count hg) hcard

end Paper60.SectionEight.Central48
