import Paper60.X0Aut.Five32

/-! # Counting involutions in the core

Multiplication by an involution exchanges the two possible square
values outside its centralizer. Apply this twice to a commuting pair
which is independent modulo the centre. -/
namespace Paper60.X0Aut.Five32
open Subgroup MulAction
open scoped commutatorElement
variable {G : Type*} [Group G] [Finite G]

def roots (H : Subgroup G) : Set G := {x | x ∈ H ∧ x^2 = 1}

private theorem balance (hZ : Nat.card (center G) = 2) (hD : _root_.commutator G ≤ center G)
    (z : G) (hz : z ∈ center G) (hne : z ≠ 1)
    (H : Subgroup G) (a : G) (ha : a ∈ H) (ha2 : a^2 = 1) :
    2 * (roots H).ncard + Nat.card ↥(H ⊓ centralizer {a} : Subgroup G) =
      2 * (roots (H ⊓ centralizer {a})).ncard + Nat.card H := by
  let L := H ⊓ centralizer {a}
  let U := (H : Set G) \ (L : Set G)
  have keep (x : G) (hx : x ∈ U) : x*a ∈ U := by
    refine ⟨H.mul_mem hx.1 ha,fun he => hx.2 ?_⟩
    exact (L.mul_mem_cancel_right (show a ∈ L from
      ⟨ha,mem_centralizer_singleton_iff.mpr (Commute.refl a)⟩)).mp he
  have flip (x : G) (hx : x ∈ U) : (x*a)^2 = 1 ↔ x^2 ≠ 1 := by
    have hh := swap hZ hD z hz hne a x (fun e => hx.2
      ⟨hx.1,mem_centralizer_singleton_iff.mpr e.symm⟩)
    have hsq : (x*a)^2 = z * x^2 := by
      rw [sq, mul_assoc, ← mul_assoc a, hh, mul_assoc z, mul_assoc x a, ← sq a, ha2,
        mul_one, ← mul_assoc, mem_center_iff.mp hz x, mul_assoc, sq]
    rw [hsq]
    rcases dichotomy hZ z hz hne (central_squares hZ hD x) with h|h
    · simp [h,hne]
    · have hzz : z*z = 1 := by
        have h := pow_card_eq_one' (x := (⟨z,hz⟩ : center G))
        rw [hZ,sq] at h
        exact congrArg (center G).subtype h
      simp [h,hne,hzz]
  have him : (fun x => x*a) '' (U ∩ roots H) = U \ roots H := by
    ext x
    constructor
    · rintro ⟨y,⟨hy,ht⟩,rfl⟩
      exact ⟨keep y hy,fun h => (flip y hy).mp h.2 ht.2⟩
    · intro hx
      exact ⟨x*a, ⟨keep x hx.1,(keep x hx.1).1,
        (flip x hx.1).mpr (fun h => hx.2 ⟨hx.1.1,h⟩)⟩, by dsimp; rw [mul_assoc, ← sq, ha2,mul_one]⟩
  have hu := Set.ncard_inter_add_ncard_sdiff_eq_ncard U (roots H)
  rw [← him,Set.ncard_image_of_injective _ (fun _ _ h => mul_right_cancel h)] at hu
  have hr : U ∩ roots H = roots H \ roots L := by
    ext x
    simp only [U, roots, Set.mem_inter_iff, Set.mem_sdiff, Set.mem_ofPred_eq, SetLike.mem_coe]
    tauto
  rw [hr] at hu
  have h1 := Set.ncard_sdiff_add_ncard_of_subset (show roots L ⊆ roots H from
    fun _ h => ⟨h.1.1,h.2⟩)
  have h2 := Set.ncard_sdiff_add_ncard_of_subset (show (L : Set G) ⊆ H from inf_le_left)
  rw [← Nat.card_coe_set_eq (s := (L : Set G)), ← Nat.card_coe_set_eq (s := (H : Set G))] at h2
  change U.ncard + Nat.card L = Nat.card H at h2
  change 2 * (roots H).ncard + Nat.card L = 2 * (roots L).ncard + Nat.card H
  omega

private theorem upper (hG : Nat.card G = 32) (hZ : Nat.card (center G) = 2)
    (hD : _root_.commutator G ≤ center G) (z : G) (hz : z ∈ center G) (hne : z ≠ 1)
    (a r : G) (ha : a ∉ center G) (hr : r ∉ center G) (har : a*r ∉ center G) :
    Nat.card ↥(centralizer {a} ⊓ centralizer {r} : Subgroup G) ≤ 8 := by
  let L := centralizer {a} ⊓ centralizer {r}
  by_contra! h
  have he (u : G) (hu : u ∉ center G) (hle : L ≤ centralizer {u}) : L = centralizer {u} := by
    have hd := (centralizer {u}).card_subgroup_dvd_card.trans hG.dvd
    have hl := L.card_subgroup_dvd_card.trans hG.dvd
    have ht : centralizer {u} < ⊤ := lt_top_iff_ne_top.mpr fun e =>
      hu ((centralizer_eq_top_iff_subset.mp e) (Set.mem_singleton _))
    have hb := card_lt_of_lt ht
    rw [card_top,hG] at hb
    have hm := card_le_of_le hle
    have test : ∀ i < 32, 8 < i → i ∣ 32 → i = 16 := by decide
    change 8 < Nat.card L at h
    exact eq_of_le_of_card_ge hle (by rw [test _ hb (by omega) hd, test _ (by omega : Nat.card L < 32) h hl])
  have heq := (he a ha inf_le_left).symm.trans (he r hr inf_le_right)
  apply har
  apply mem_center_iff.mpr
  intro x
  have iff : Commute x a ↔ Commute x r := by
    rw [← mem_centralizer_singleton_iff, heq, mem_centralizer_singleton_iff]
  by_cases hx : Commute x a
  · exact (hx.mul_right (iff.mp hx)).eq
  have hzz : z*z = 1 := by
    have h := pow_card_eq_one' (x := (⟨z,hz⟩ : center G))
    rw [hZ,sq] at h
    exact congrArg (center G).subtype h
  rw [← mul_assoc, swap hZ hD z hz hne x a hx, mul_assoc z, mul_assoc a,
    swap hZ hD z hz hne x r (mt iff.mpr hx), ← mul_assoc a, mem_center_iff.mp hz a,
    ← mul_assoc, ← mul_assoc z z, hzz, one_mul, mul_assoc]

private theorem lower (z : G) (hz : z ∈ center G) (hne : z ≠ 1) (hz2 : z^2 = 1)
    (a r : G) (ha : a ∉ center G) (hr : r ∉ center G) (har : a*r ∉ center G)
    (h1 : a^2 = 1) (h2 : r^2 = 1) (hc : Commute a r) :
    8 ≤ (roots (centralizer {a} ⊓ centralizer {r})).ncard := by
  let L := centralizer {a} ⊓ centralizer {r}
  let S : Set G := {1,a,r,a*r}
  have ha1 : a ≠ 1 := fun e => ha (e ▸ (center G).one_mem)
  have hr1 : r ≠ 1 := fun e => hr (e ▸ (center G).one_mem)
  have he : a ≠ r := fun e => har (by rw [← e,← sq,h1]; exact one_mem _)
  have he1 : a*r ≠ 1 := fun e => har (e ▸ (center G).one_mem)
  have hs : S.ncard = 4 := by
    unfold S
    rw [Set.ncard_insert_of_notMem,Set.ncard_insert_of_notMem,Set.ncard_pair] <;>
      simp [he,ha1,hr1, Ne.symm ha1, Ne.symm hr1,Ne.symm he1]
  have hsub : S ⊆ roots L := by
    have hma : a ∈ L := ⟨mem_centralizer_singleton_iff.mpr (Commute.refl _),
      mem_centralizer_singleton_iff.mpr hc⟩
    have hmr : r ∈ L := ⟨mem_centralizer_singleton_iff.mpr hc.symm,
      mem_centralizer_singleton_iff.mpr (Commute.refl _)⟩
    simp only [S, Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨⟨one_mem _,one_pow _⟩,⟨hma,h1⟩,⟨hmr,h2⟩,
      ⟨L.mul_mem hma hmr,by rw [hc.mul_pow,h1,h2,one_mul]⟩⟩
  have hd : Disjoint S ((z * ·) '' S) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨y,hy,rfl⟩
    have hn : z ∉ S := by
      simp only [S,Set.mem_insert_iff,Set.mem_singleton_iff]
      rintro (h|h|h|h) <;> subst z <;> contradiction
    apply hn
    have hyy := (hsub hy).2
    have hzy : z = z*y*y := by rw [mul_assoc, ← sq,hyy,mul_one]
    rw [hzy]
    change z*y ∈ S at hx
    generalize z*y = w at hx ⊢
    rw [sq] at h1 h2
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      simp [S, mul_assoc,h1,h2,hc.symm.eq] <;> grind [mul_assoc, hc.eq]
  have hi : S ∪ ((z * ·) '' S) ⊆ roots L := by
    refine Set.union_subset hsub ?_
    rintro _ ⟨x,hx,rfl⟩
    have hm : z ∈ L := ⟨center_le_centralizer _ hz,center_le_centralizer _ hz⟩
    have hzc : Commute z x := (mem_center_iff.mp hz x).symm
    exact ⟨L.mul_mem hm (hsub hx).1,by rw [hzc.mul_pow,hz2,(hsub hx).2,one_mul]⟩
  have h := Set.ncard_le_ncard hi
  rw [Set.ncard_union_eq hd, Set.ncard_image_of_injective _ (fun _ _ h => mul_left_cancel h), hs] at h
  exact h

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

theorem no_five (hG : Nat.card G = 32) (a b r : G)
    (hab : ∃ w : G, w*a*w⁻¹ = b ∧ b ≠ a)
    (hr : r ≠ 1 ∧ r ≠ a ∧ r ≠ b ∧ r ≠ b*a)
    (h1 : a^2 = 1) (h2 : r^2 = 1) (hc : Commute a r)
    (f : MulAut G) : orderOf f ≠ 5 := by
  intro hf
  obtain ⟨w,hw,hne⟩ := hab
  have ha : a ∉ center G := by
    intro h
    apply hne
    rw [← hw,mem_center_iff.mp h w,mul_assoc,mul_inv_cancel,mul_one]
  have hn : ¬ IsMulCommutative G := fun h =>
    ha (mem_center_iff.mpr fun x => h.is_comm.comm x a)
  obtain ⟨hZ,hF,hD⟩ := structure_of_five hG hn f hf
  let z := b*a
  have hz : z ∈ center G := by
    have hh : ⁅w,a⁆ ∈ center G := hD (commutator_mem_commutator (mem_top w) (mem_top a))
    rwa [commutatorElement_def, hw, show a⁻¹ = a from inv_eq_of_mul_eq_one_left (by rw [← sq,h1])] at hh
  have hz1 : z ≠ 1 := fun h => hne (mul_right_cancel (show b*a = a*a by rw [← sq,h1]; exact h))
  have hz2 : z^2 = 1 := by
    have h := pow_card_eq_one' (x := (⟨z,hz⟩ : center G))
    rw [hZ] at h
    exact congrArg (center G).subtype h
  have hrz : r ∉ center G := by
    intro h
    rcases dichotomy hZ z hz hz1 h with he|he
    · exact hr.1 he
    · exact hr.2.2.2 he
  have har : a*r ∉ center G := by
    intro h
    rcases dichotomy hZ z hz hz1 h with he|he
    · exact hr.2.1 (mul_left_cancel (show a*r = a*a by rw [he,← sq,h1]))
    · exact hr.2.2.1 (mul_right_cancel (show r*a = b*a by rw [hc.symm.eq]; exact he))
  let C := centralizer {a} ⊓ centralizer {r}
  have hu := upper hG hZ hD z hz hz1 a r ha hrz har
  have hl := lower z hz hz1 hz2 a r ha hrz har h1 h2 hc
  have hs : (roots C).ncard ≤ Nat.card C := by
    change _ ≤ Nat.card (C : Set G)
    rw [Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard (fun _ hx => hx.1)
  have he := balance hZ hD z hz hz1 ⊤ a (mem_top _) h1
  rw [top_inf_eq, card_top, hG] at he
  have he' := balance hZ hD z hz hz1 (centralizer {a}) r
    (mem_centralizer_singleton_iff.mpr hc.symm) h2
  have ht : (roots (⊤ : Subgroup G)).ncard = 20 := by
    change 2 * _ + Nat.card C = 2 * (roots C).ncard + _ at he'
    change Nat.card C ≤ 8 at hu
    change 8 ≤ (roots C).ncard at hl
    omega
  have hm := SectionEight.Central48.fixed_mod (X := G) (S := roots ⊤) hf
    (fun g _ x hx => ⟨mem_top _, (map_pow g x 2).symm.trans (by rw [hx.2,map_one])⟩)
  have hi : roots ⊤ ∩ fixedBy G f = (center G : Set G) := by
    rw [hF]
    apply Set.inter_eq_self_of_subset_right
    intro x hx
    refine ⟨mem_top _, ?_⟩
    rcases dichotomy hZ z hz hz1 (hF.symm ▸ (show x ∈ fixed f from hx)) with h|h
    · rw [h,one_pow]
    · rw [h,hz2]
  rw [hi, Nat.card_coe_set_eq, ht] at hm
  change 20 % 5 = Nat.card (center G) % 5 at hm
  rw [hZ] at hm
  contradiction

end Paper60.X0Aut.Five32
