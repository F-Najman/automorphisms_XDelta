import Mathlib.GroupTheory.Sylow
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.Tactic.IntervalCases

/-! # A common nonabelian centralizer of two nonconjugate elements -/

namespace Paper60.SectionEight.CentralNormalizer

open Subgroup

variable {G : Type*} [Group G] [Finite G]

private theorem center_le_four (H : Subgroup G) (hc : Nat.card H = 16)
    (hn : ¬ IsMulCommutative H) : Nat.card (center H) ≤ 4 := by
  by_contra! h
  have hi := (center H).index_mul_card
  rw [hc] at hi
  have hi' : (center H).index ≤ 3 := by
    have := Nat.mul_le_mul_left (center H).index (show 5 ≤ Nat.card (center H) from h)
    omega
  have hd := (center H).index_dvd_card
  rw [hc] at hd
  have : IsCyclic (H ⧸ center H) := by
    have hor : (center H).index = 1 ∨ (center H).index = 2 := by
      have := (center H).index_pos
      interval_cases (center H).index <;> simp_all
    rcases hor with h1 | h2
    · have hq : Nat.card (H ⧸ center H) = 1 := (center H).index_eq_card.symm.trans h1
      have := (Nat.card_eq_one_iff_unique.mp hq).1
      infer_instance
    · exact isCyclic_of_prime_card ((center H).index_eq_card.symm.trans h2)
  exact hn (isMulCommutative_of_isCyclic_quotient_center_self H)

/-- The normalizer must fix one of the two elements. Indeed, the centre of a
nonabelian group of order 16 has at most three nonidentity elements. -/
theorem normalizer_eq (H : Subgroup G) (hc : Nat.card H = 16) (hn : ¬ IsMulCommutative H)
    {d e : G} (hd : d ≠ 1) (he : e ≠ 1) (hdc : centralizer {d} = H) (hec : centralizer {e} = H)
    (hne : ∀ g : G, g * d * g⁻¹ ≠ e) : normalizer (H : Set G) = H := by
  classical
  refine le_antisymm ?_ le_normalizer
  intro g hg
  by_contra hg'
  have central (x : G) (hx : centralizer {x} = H) : ∃ y : center H, y.val.val = x := by
    have hxH : x ∈ H := by rw [← hx, mem_centralizer_singleton_iff]
    refine ⟨⟨⟨x, hxH⟩, mem_center_iff.mpr fun z => Subtype.ext ?_⟩, rfl⟩
    exact (mem_centralizer_singleton_iff.mp (hx.symm ▸ z.2 : (z : G) ∈ centralizer {x})).eq
  obtain ⟨a, ha⟩ := central d hdc
  obtain ⟨b, hb⟩ := central e hec
  let f := H.normalizerMonoidHom ⟨g, hg⟩
  have inC (y : center H) : f y.val ∈ center H := by
    exact (map_center_eq f).le ⟨y.val, y.2, rfl⟩
  let a' : center H := ⟨f a.val, inC a⟩
  let b' : center H := ⟨f b.val, inC b⟩
  let v : center H → G := fun z => z.val.val
  have ha' : v a' = g * d * g⁻¹ := by rw [← ha]; rfl
  have hb' : v b' = g * e * g⁻¹ := by rw [← hb]; rfl
  have de : d ≠ e := by simpa using hne 1
  have ed : g * e * g⁻¹ ≠ d := by
    intro h
    apply hne g⁻¹
    rw [← h]
    simp [mul_assoc]
  have dd : g * d * g⁻¹ ≠ d := fun h =>
    hg' (hdc ▸ (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h)))
  have ee : g * e * g⁻¹ ≠ e := fun h =>
    hg' (hec ▸ (mem_centralizer_singleton_iff.mpr (mul_inv_eq_iff_eq_mul.mp h)))
  have h1 : g * d * g⁻¹ ≠ 1 := by simpa using (MulAut.conj g).injective.ne hd
  have h2 : g * e * g⁻¹ ≠ 1 := by simpa using (MulAut.conj g).injective.ne he
  have h3 : g * d * g⁻¹ ≠ g * e * g⁻¹ := (MulAut.conj g).injective.ne de
  have hcard : ({a', b', a, b, 1} : Finset (center H)).card = 5 := by
    have ha0 : v a = d := ha
    have hb0 : v b = e := hb
    have hv : v 1 = 1 := rfl
    have h4 := hne g
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton] <;> simp only [Finset.mem_insert,
        Finset.mem_singleton] <;> grind
  let := Fintype.ofFinite (center H)
  have := Finset.card_le_univ ({a', b', a, b, 1} : Finset (center H))
  rw [hcard, ← Nat.card_eq_fintype_card] at this
  exact absurd this (by have := center_le_four H hc hn; omega)

end Paper60.SectionEight.CentralNormalizer
