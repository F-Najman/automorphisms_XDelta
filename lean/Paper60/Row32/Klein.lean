import Paper60.SectionEight.DiamondStabilizer
import Paper60.SectionEight.Central48Hurwitz

/-! # Three conjugate involutions in genus five

The three nonidentity elements in a Klein group cannot all have eight
fixed points on such a surface. Indeed, their fixed loci are disjoint by
cyclicity of the point stabilizers, and the total different has degree
at most sixteen.
-/

namespace Paper60.Row32

open TauCeti TauCeti.RiemannSurface MeromorphicFunction Paper60.PlaceStab
open Subgroup MulAction SectionEight
open scoped Manifold ContDiff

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

variable {X : Type} [TopologicalSpace X] [ChartedSpace ℂ X] [IsManifold 𝓘(ℂ) 1 X]
  [CompactSpace X] [T2Space X] [ConnectedSpace X]

local notation "FX" => MeromorphicFunction X
local notation "B" => (X ≃ₘ⟮𝓘(ℂ), 𝓘(ℂ)⟯ X)

local instance : MulAction B X where
  smul g x := g x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

/-- Count a set of ramified points by the degree of the different. -/
theorem ramified_bound [Finite B] (hg : genus ℂ FX = 5) (H : Subgroup B) [Finite H]
    (T : Set X) (hT : ∀ x ∈ T, ∃ u ∈ H, u ≠ 1 ∧ u x = x) :
    T.ncard ≤ 8 + 2 * Nat.card H := by
  classical
  let G := H.map autField.toMonoidHom
  have hc : Nat.card G = Nat.card H := card_map_of_injective autField.injective
  let : Finite G := Nat.finite_of_card_ne_zero (by rw [hc]; exact Nat.card_pos.ne')
  let E := IntermediateField.fixedField G
  have hFE := fixedField_isFunctionField G
  let D := Divisor.tameDifferent ℂ FX hFE
  have hsub : place '' T ⊆ (D.support : Set (Place ℂ FX)) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, hne, hfix⟩ := hT _ hx
    have hu' : u ∈ H ⊓ stabilizer B x := ⟨hu, hfix⟩
    have hl := Nat.le_of_dvd Nat.card_pos ((H ⊓ stabilizer B x).orderOf_dvd_natCard hu')
    have ho := mt orderOf_eq_one_iff.mp hne
    have hp := orderOf_pos u
    rw [Finset.mem_coe, Finsupp.mem_support_iff, show D (place x) = _ from
      Divisor.coeff_tameDifferent ℂ FX hFE (place x), Central48.ram_stab H x]
    omega
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_image_of_injective _ place_injective, Set.ncard_coe_finset] at hcard
  have hdeg : (D.support.card : ℤ) ≤ Divisor.degree D := by
    rw [Divisor.degree_eq_sum_support, show (D.support.card : ℤ) = D.support.card • (1 : ℤ) by simp,
      ← Finset.sum_const]
    apply Finset.sum_le_sum
    intro P hP
    have hn := Finsupp.mem_support_iff.mp hP
    rw [show D P = _ from Divisor.coeff_tameDifferent ℂ FX hFE P] at hn ⊢
    rw [place_degree_eq_one]
    have := Place.ramificationIdx_pos (IntermediateField.fixedField G) P
    simp only [Nat.cast_one, mul_one]
    omega
  have hRH := (two_mul_genus_sub_two_eq_iff_forall_isTame hFE
    (MeromorphicFunction.isFunctionField (X := X))
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ E)
    (isIntegrallyClosedIn_of_isAlgClosed : IsIntegrallyClosedIn ℂ FX)).mpr
    (fun P ↦ Place.isTame_of_charZero ℂ E P)
  rw [geometricDegree_eq_finrank, ← IsGaloisGroup.card_eq_finrank G E FX, hc, hg] at hRH
  have : (D.support.card : ℤ) ≤ 8 + 2 * (Nat.card H : ℤ) := by
    norm_num only [Nat.cast_ofNat] at hRH
    nlinarith [show (0 : ℤ) ≤ (Nat.card H : ℤ) * (genus ℂ E : ℤ) by positivity]
  omega

variable [Finite (MeromorphicFunction X ≃ₐ[ℂ] MeromorphicFunction X)]

private theorem disjoint_fixed [Finite B] {d e : B} (hd : orderOf d = 2) (he : orderOf e = 2)
    (hne : d ≠ e) : Disjoint {x : X | d x = x} {x : X | e x = x} := by
  classical
  apply Set.disjoint_left.mpr
  intro x hd' he'
  let H := stabilizer B x
  let : IsCyclic H := DiamondStabilizer.cyclic_of_fixed H x (fun _ h => h)
  let : Fintype H := Fintype.ofFinite H
  let u : H := ⟨d, hd'⟩
  let v : H := ⟨e, he'⟩
  have hu : orderOf u = 2 := (orderOf_coe u).symm.trans hd
  have hv : orderOf v = 2 := (orderOf_coe v).symm.trans he
  have hc := IsCyclic.card_orderOf_eq_totient
    (show 2 ∣ Fintype.card H by rw [← hu]; exact orderOf_dvd_card)
  exact hne (congrArg Subtype.val (Finset.card_le_one.mp (hc.trans_le (by decide)) _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩) _
    (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩)))

/-- Three distinct involutions in a Klein group cannot each fix eight or more points. -/
theorem no_klein [Finite B] (hg : genus ℂ FX = 5) {d e : B}
    (hd : orderOf d = 2) (he : orderOf e = 2) (hne : d ≠ e) (hde : Commute d e)
    (hd' : 8 ≤ {x : X | d x = x}.ncard) (he' : 8 ≤ {x : X | e x = x}.ncard)
    (hp' : 8 ≤ {x : X | (d * e) x = x}.ncard) : False := by
  obtain ⟨hp, H, hc, hH⟩ := klein hd he hne hde
  let : Finite H := Nat.finite_of_card_ne_zero (by omega)
  have hd1 := (orderOf_eq_prime_iff.mp hd).2
  have he1 := (orderOf_eq_prime_iff.mp he).2
  have hp1 := (orderOf_eq_prime_iff.mp hp).2
  have hdp : d ≠ d * e := fun h => he1 (mul_left_cancel (h.symm.trans (mul_one d).symm))
  have hep : e ≠ d * e := fun h => hd1 (mul_right_cancel (h.symm.trans (one_mul e).symm))
  have hdf := (Central48.order_two_count hg _ hd).2
  have hef := (Central48.order_two_count hg _ he).2
  have hpf := (Central48.order_two_count hg _ hp).2
  have h := ramified_bound hg H
    ({x : X | d x = x} ∪ {x : X | e x = x} ∪ {x : X | (d * e) x = x}) (by
      rintro x ((hx | hx) | hx)
      · exact ⟨d, by rw [← SetLike.mem_coe, hH]; simp, hd1, hx⟩
      · exact ⟨e, by rw [← SetLike.mem_coe, hH]; simp, he1, hx⟩
      · exact ⟨d * e, by rw [← SetLike.mem_coe, hH]; simp, hp1, hx⟩)
  rw [hc, Set.ncard_union_eq (Set.disjoint_union_left.mpr
    ⟨disjoint_fixed hd hp hdp, disjoint_fixed he hp hep⟩) (hdf.union hef) hpf,
    Set.ncard_union_eq (disjoint_fixed hd he hne) hdf hef] at h
  omega

end Paper60.Row32
