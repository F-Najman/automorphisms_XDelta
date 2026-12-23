import Paper60.SectionEight.ThirtySixConjugates
import Paper60.SectionEight.ThirtyFour
import Paper60.SectionEight.ThirtySigns

/-! # Every automorphism of X₁(30) descends to the genus-five curve

If descent failed, the group would have order 384, the centralizer of the
upper deck involution would have index three and the diamond normalizer
index six. The signature (2,3,8) makes the two sign characters on these
cosets dependent. This puts the square `k` of the order-eight modular
generator `t` in the normal core of the diamond normalizer.

Then `k` commutes with each of its conjugates. For a conjugate with a
different square this is `ThirtyFreePair.commute_of_distinct_squares`.
A conjugate with the same square comes from the centralizer, in which the
diamond normalizer has index two. Hence `t` normalizes the conjugate cyclic
group of order four, and conjugation by `t² = k` acts trivially on it. The
normal closure of `k` is therefore abelian. As in
`central_of_three_diamonds`, two of its quartic generators with distinct
squares would give a free action of order 16 in genus nine.
-/

namespace Paper60.SectionEight.Thirty

open Group Subgroup TauCeti Paper60.Analytic ClaudeWork.DescentModular ThirtyCovers

noncomputable section
attribute [local instance] finite_aut finite_field_aut
local instance : CompactSpace X :=
  H.isCofinite_map_sl2zToPSL2R.compactSpace_compactifiedQuotient

/-- If `t` normalizes a cyclic group of order four, then `t²` centralizes it. -/
private theorem commute_sq_of_normalizes {A : Type*} [Group A] [Finite A] {t u : A}
    (hu : orderOf u = 4) (hn : t ∈ normalizer (zpowers u : Set A)) : Commute (t ^ 2) u := by
  classical
  have hm : t * u * t⁻¹ ∈ zpowers u := (mem_normalizer_iff.mp hn u).mp (mem_zpowers u)
  have ho : orderOf (t * u * t⁻¹) = 4 := by
    rw [← MulAut.conj_apply, MulEquiv.orderOf_eq]
    exact hu
  rw [mem_zpowers_iff_mem_range_orderOf, hu] at hm
  obtain ⟨i, hi, he⟩ := Finset.mem_image.mp hm
  have hu4 : u ^ 4 = 1 := by rw [← hu]; exact pow_orderOf_eq_one u
  have hconj : t ^ 2 * u * (t ^ 2)⁻¹ = t * (t * u * t⁻¹) * t⁻¹ := by
    rw [sq, mul_inv_rev]; simp only [mul_assoc]
  rw [Finset.mem_range] at hi
  interval_cases i
  · rw [← he, pow_zero, orderOf_one] at ho
    exact absurd ho (by decide)
  · rw [pow_one] at he
    have hc : Commute t u := by
      rw [commute_iff_eq]
      calc t * u = t * u * t⁻¹ * t := by group
        _ = u * t := by rw [← he]
    exact hc.pow_left 2
  · rw [← he, orderOf_pow, hu] at ho
    exact absurd ho (by decide)
  · rw [commute_iff_eq]
    have h3 : t * u ^ 3 * t⁻¹ = (t * u * t⁻¹) ^ 3 := by
      simp only [← MulAut.conj_apply, map_pow]
    have h9 : (u ^ 3) ^ 3 = u := by
      rw [← pow_mul, show 3 * 3 = 4 * 2 + 1 by rfl, pow_succ, pow_mul, hu4, one_pow, one_mul]
    have hk : t ^ 2 * u * (t ^ 2)⁻¹ = u := by rw [hconj, ← he, h3, ← he, h9]
    calc t ^ 2 * u = t ^ 2 * u * (t ^ 2)⁻¹ * t ^ 2 := by group
      _ = u * t ^ 2 := by rw [hk]

/-- The square of the order-eight generator commutes with all of its conjugates,
provided it lies in the normal core of the diamond normalizer. -/
private theorem commute_conjugates {t : G} (ht : orderOf t = 8) (htN : t ∈ N)
    (hk : K = zpowers (t ^ 2)) (hcen : centralizer {t ^ 4} = C)
    (hNC : (N.subgroupOf C).Normal) (hcore : t ^ 2 ∈ N.normalCore) (g : G) :
    Commute (t ^ 2) (MulAut.conj g (t ^ 2)) := by
  let k := t ^ 2
  let u := MulAut.conj g k
  have ho : orderOf k = 4 := by unfold k; rw [orderOf_pow, ht]; decide
  have hu : orderOf u = 4 := ((MulAut.conj g).orderOf_eq _).trans ho
  by_cases he : u ^ 2 = k ^ 2
  · -- the conjugating element centralizes `t⁴`, so it lies in `C`
    have hgC : g ∈ C := by
      rw [← hcen]
      apply mem_centralizer_singleton_iff.mpr
      have h4 : k ^ 2 = t ^ 4 := (pow_mul t 2 2).symm
      unfold u at he
      rw [← map_pow, MulAut.conj_apply, h4] at he
      exact mul_inv_eq_iff_eq_mul.mp he
    -- `N` is normal in `C`, so `t` normalizes the conjugate cyclic group
    have hmem : g⁻¹ * t * g ∈ N := by
      have h := hNC.conj_mem ⟨t, N_le_C htN⟩ (mem_subgroupOf.mpr htN) ⟨g⁻¹, inv_mem hgC⟩
      simpa using mem_subgroupOf.mp h
    have hn : t ∈ normalizer (zpowers u : Set G) := by
      change t ∈ normalizer (zpowers ((MulAut.conj g).toMonoidHom k) : Set G)
      rw [← MonoidHom.map_zpowers, ← hk, ← map_equiv_normalizer_eq]
      refine ⟨(MulAut.conj g).symm t, ?_, (MulAut.conj g).apply_symm_apply _⟩
      rw [MulAut.conj_symm_apply]
      exact hmem
    exact commute_sq_of_normalizes hu hn
  · have h₁ : k ∈ normalizer (zpowers u : Set G) := normalizes_conjugate hk g hcore
    have h₂ : u ∈ normalizer (zpowers k : Set G) := by
      rw [← hk]
      exact N.normalCore_le (Normal.conj_mem _ hcore g)
    exact ThirtyFreePair.commute_of_distinct_squares ho hu (Ne.symm he) h₁ h₂

private theorem commutative_closure' {k : G} (hcomm : ∀ g : G, Commute k (MulAut.conj g k)) :
    normalClosure {k} ≤ centralizer (normalClosure {k} : Set G) := by
  apply normalClosure_le_normal
  apply Set.singleton_subset_iff.mpr
  rw [normalClosure, centralizer_closure]
  intro a ha
  obtain ⟨b,hb,h⟩ := mem_conjugatesOfSet_iff.mp ha
  rw [show b = k from hb] at h
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  exact (hcomm g).eq.symm

/-- **Descent.** Every automorphism of the compact analytic X₁(30) normalizes
the upper deck group, so it descends to the genus-five curve of Table 1, row 8. -/
theorem descent : C = ⊤ := by
  by_contra hn
  obtain ⟨hg, hc, hi'⟩ := descent_alternatives.resolve_left hn
  obtain ⟨hN6, hN64, _⟩ := six_conjugates hn
  obtain ⟨t, w, hm, ht, hk, hj, hf, hwm, hw, _, hinv⟩ := witnesses
  let k := t ^ 2
  have ho : orderOf k = 4 := by unfold k; rw [orderOf_pow, ht]; decide
  have he : k ^ 2 = t ^ 4 := (pow_mul t 2 2).symm
  have hz : t ^ 4 ≠ 1 := by rw [Ne, ← orderOf_dvd_iff_pow_eq_one, ht]; decide
  have hcen := centralizer_eq (show t ^ 4 ∈ J by rw [hj]; exact mem_zpowers _) hz
  have hw2 : w ^ 2 = 1 := by rw [← hw]; exact pow_orderOf_eq_one w
  have hcore : k ∈ N.normalCore :=
    ThirtySigns.sq_mem_normalCore N_le_C hN6 hi' (M_le_N hm) (M_le_N hwm) ht hw2 hinv
      (fun f g a b => ThirtyFour.dependent (X := X) genus_field hg f g a b)
  have hNC : (N.subgroupOf C).Normal := by
    apply normal_of_index_eq_two
    have hr := relIndex_mul_index N_le_C
    rw [hN6, hi'] at hr
    change (N.subgroupOf C).index * 3 = 6 at hr
    omega
  have hcomm := commutative_closure' (commute_conjugates ht (M_le_N hm) hk hcen hNC hcore)
  have hle : normalClosure {k} ≤ C := (normalClosure_le_normal
    (Set.singleton_subset_iff.mpr hcore)).trans (N.normalCore_le.trans N_le_C)
  have hclass : (conjugatesOf (t ^ 4)).ncard = 3 := by
    rw [← index_centralizer_eq_ncard, hcen, hi']
  obtain ⟨g, hg'⟩ : ∃ g : G, g ∉ C := by
    by_contra! h
    exact hn (top_unique (fun g _ => h g))
  let u := MulAut.conj g k
  have hu : orderOf u = 4 := ((MulAut.conj g).orderOf_eq _).trans ho
  have h₁ : k ∈ normalizer (zpowers u : Set G) := normalizes_conjugate hk g hcore
  have h₂ : u ∈ normalizer (zpowers k : Set G) := by
    rw [← hk]
    exact N.normalCore_le (Normal.conj_mem _ hcore g)
  have fz := hf _ (pow_mem (mem_zpowers _) 4) hz
  have fk : ∀ x : X, (k ^ 2) x ≠ x := he.symm ▸ fz
  have fu : ∀ x : X, (u ^ 2) x ≠ x := by
    unfold u
    rw [← map_pow]
    exact free_conjugate fk g
  apply ThirtyFreePair.no_pair (X := X) genus_field ho hu h₁ h₂ fk fu
  have hmem : k ∈ normalClosure {k} := subset_normalClosure (Set.mem_singleton _)
  rcases ThirtyQuarticClosure.squares C hc (M_le_C hm) (M_le_C hwm) ht hinv hclass
      hle hcomm hmem (show u ∈ normalClosure {k} from Normal.conj_mem _ hmem g) with h | h
  · apply (hg' _).elim
    rw [← hcen, ← he]
    apply mem_centralizer_singleton_iff.mpr
    have eq : (k ^ 2)⁻¹ = k ^ 2 := by
      apply inv_eq_of_mul_eq_one_right
      rw [← sq, ← pow_mul]
      exact orderOf_dvd_iff_pow_eq_one.mp ho.dvd
    unfold u at h
    rw [← map_pow, mul_eq_one_iff_inv_eq, eq, MulAut.conj_apply] at h
    exact mul_inv_eq_iff_eq_mul.mp h.symm
  · obtain ⟨a, ha⟩ := isConj_iff.mp h
    rw [← ha]
    exact free_conjugate fz a

/-- Every automorphism of X₁(30) descends to the genus-five intermediate curve. -/
theorem descends (u : G) :
    ∃ v : Aut (gammaDelta 30 D), ∀ x : X, forget hD (u x) = v (forget hD x) := by
  have hu : u ∈ C := by rw [descent]; trivial
  exact ⟨descend ⟨u, hu⟩, DiamondDeck.descent_apply hD cover_upper.2 ⟨u, hu⟩⟩

/-- The full group has twice as many elements as the image of descent. -/
theorem card_eq_two_mul_descend : Nat.card G = 2 * Nat.card descend.range := by
  have hc := card_centralizer
  rw [descent, card_top] at hc
  exact hc

end
end Paper60.SectionEight.Thirty
