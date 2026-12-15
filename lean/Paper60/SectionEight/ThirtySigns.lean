import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.IndexNormal
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.Tactic.IntervalCases

/-! # Signs on six and three cosets

Let `N ≤ C` have indices six and three, and let `t, w ∈ N` with `t` of order
eight and `w` an involution inverting `t`. Both elements fix the two cosets
of `N` inside `C`. If `t²` moved a coset of `N`, then `t` would act by a
four-cycle on the six cosets of `N` and by a transposition on the three cosets
of `C`. One of `w` and `t * w` would then be odd on three letters and even on
six. The two sign characters would be independent.
-/

namespace Paper60.SectionEight.ThirtySigns

open Equiv Equiv.Perm Subgroup

section Perm

variable {α : Type*} [Fintype α] [DecidableEq α]

private theorem eq_two_of_mem {σ : Perm α} (h : orderOf σ ∣ 2) {m : ℕ} (hm : m ∈ σ.cycleType) :
    m = 2 := by
  have hd := (dvd_of_mem_cycleType hm).trans h
  have hl := two_le_of_mem_cycleType hm
  have hu := Nat.le_of_dvd (by decide) hd
  omega

private theorem card_support_of_involution {σ : Perm α} (h : orderOf σ ∣ 2) :
    σ.cycleType.sum = 2 * Multiset.card σ.cycleType := by
  have hrep : σ.cycleType = Multiset.replicate (Multiset.card σ.cycleType) 2 :=
    Multiset.eq_replicate.mpr ⟨rfl, fun m hm => eq_two_of_mem h hm⟩
  rw [hrep, Multiset.sum_replicate, Multiset.card_replicate, smul_eq_mul, mul_comm]

/-- An involution moving exactly `2 * n` points has sign `(-1) ^ n`. -/
private theorem sign_of_involution {σ : Perm α} (h : orderOf σ ∣ 2) :
    sign σ = (-1) ^ (σ.support.card / 2) := by
  rw [sign_of_cycleType, ← sum_cycleType, card_support_of_involution h,
    Nat.mul_div_cancel_left _ (by decide), pow_add, pow_mul]
  simp

/-- A permutation of order dividing eight that moves at most four points and
whose square is nontrivial is a four-cycle. -/
private theorem sign_four {σ : Perm α} (ho : orderOf σ ∣ 8) (hs : σ.support.card ≤ 4)
    (h2 : σ ^ 2 ≠ 1) : sign σ = -1 := by
  have hb (m : ℕ) (hm : m ∈ σ.cycleType) : m = 2 ∨ m = 4 ∨ m = 8 := by
    have hd := (dvd_of_mem_cycleType hm).trans ho
    have hl := two_le_of_mem_cycleType hm
    have hu := Nat.le_of_dvd (by decide : 0 < 8) hd
    interval_cases m <;> simp_all
  have hle (m : ℕ) (hm : m ∈ σ.cycleType) : m ≤ 4 :=
    ((Multiset.le_sum_of_mem hm).trans (sum_cycleType σ).le).trans hs
  obtain ⟨m, hm, h4⟩ : ∃ m ∈ σ.cycleType, m = 4 := by
    by_contra! hn
    apply h2
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
    intro m hm
    rcases hb m hm with rfl | rfl | rfl
    · exact dvd_refl _
    · exact absurd rfl (hn 4 hm)
    · exact absurd (hle 8 hm) (by decide)
  subst h4
  obtain ⟨s, he⟩ := Multiset.exists_cons_of_mem hm
  have hz : s = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
    have hl := Multiset.le_sum_of_mem ha
    have h2 := two_le_of_mem_cycleType (σ := σ) (n := a) (by rw [he]; simp [ha])
    have hsum := sum_cycleType σ
    rw [he, Multiset.sum_cons] at hsum
    omega
  rw [sign_of_cycleType, he, hz]
  decide

/-- On three letters a nontrivial permutation of order dividing eight is a
transposition. -/
private theorem sign_three {σ : Perm α} (hc : Fintype.card α = 3) (ho : orderOf σ ∣ 8)
    (hn : σ ≠ 1) : sign σ = -1 ∧ σ.support.card = 2 := by
  have hb (m : ℕ) (hm : m ∈ σ.cycleType) : m = 2 := by
    have hd := (dvd_of_mem_cycleType hm).trans ho
    have hl := two_le_of_mem_cycleType hm
    have hu := ((Multiset.le_sum_of_mem hm).trans (sum_cycleType_le σ)).trans hc.le
    interval_cases m <;> simp_all
  have ho2 : orderOf σ ∣ 2 := by
    rw [← lcm_cycleType, Multiset.lcm_dvd]
    intro m hm
    rw [hb m hm]
  have hs : σ.support.card = 2 := by
    have hpos := Equiv.Perm.two_le_card_support_of_ne_one hn
    have hle := σ.support.card_le_univ
    rw [hc] at hle
    have he := card_support_of_involution ho2
    rw [sum_cycleType] at he
    omega
  refine ⟨?_, hs⟩
  rw [sign_of_involution ho2, hs]
  decide

end Perm

variable {A : Type*} [Group A] [Finite A]

/-- If `t²` moves a coset of `N`, the sign characters on the cosets of `C`
and of `N` are independent. Equivalently, dependence puts `t²` in the
normal core of `N`. -/
theorem sq_mem_normalCore {N C : Subgroup A} (hNC : N ≤ C) (hN : N.index = 6)
    (hC : C.index = 3) {t w : A} (ht : t ∈ N) (hw : w ∈ N) (hto : orderOf t = 8)
    (hw2 : w ^ 2 = 1) (hinv : w * t * w⁻¹ = t⁻¹)
    (hdep : ∀ (f g : A →* ℤˣ) (a b : A), f a = -1 → g a = 1 → f b = -1 → g b = -1 → False) :
    t ^ 2 ∈ N.normalCore := by
  classical
  by_contra hcore
  let : Fintype (A ⧸ N) := Fintype.ofFinite _
  let : Fintype (A ⧸ C) := Fintype.ofFinite _
  let πN := MulAction.toPermHom A (A ⧸ N)
  let πC := MulAction.toPermHom A (A ⧸ C)
  have hπN (g x : A) : πN g (x : A ⧸ N) = ((g * x : A) : A ⧸ N) := rfl
  have hπC (g x : A) : πC g (x : A ⧸ C) = ((g * x : A) : A ⧸ C) := rfl
  have cardN : Fintype.card (A ⧸ N) = 6 := by
    rw [← Nat.card_eq_fintype_card, ← index_eq_card, hN]
  have cardC : Fintype.card (A ⧸ C) = 3 := by
    rw [← Nat.card_eq_fintype_card, ← index_eq_card, hC]
  -- `N` has index two in `C`
  have hrel : (N.subgroupOf C).index = 2 := by
    have hm := relIndex_mul_index hNC
    rw [hN, hC] at hm
    change (N.subgroupOf C).index * 3 = 6 at hm
    omega
  have hmem (x y : A) (hx : x ∈ C) (hy : y ∈ C) (hxN : x ∉ N) (hyN : y ∉ N) : x⁻¹ * y ∈ N := by
    have h := (mul_mem_iff_of_index_two hrel (a := (⟨x, hx⟩ : C)⁻¹) (b := ⟨y, hy⟩)).mpr
      (iff_of_false (fun h => hxN (by simpa using (mem_subgroupOf.mp h))) (fun h => hyN h))
    exact mem_subgroupOf.mp h
  have hnorm : (N.subgroupOf C).Normal := normal_of_index_eq_two hrel
  obtain ⟨c, hcC, hcN⟩ : ∃ c ∈ C, c ∉ N := by
    by_contra! h
    have he : N = C := le_antisymm hNC h
    rw [he, hC] at hN
    omega
  have hcoset (x : A) (hx : x ∈ C) : (x : A ⧸ N) = ((1 : A) : A ⧸ N) ∨ (x : A ⧸ N) = c := by
    by_cases hxN : x ∈ N
    · left
      exact QuotientGroup.eq.mpr (by simpa using hxN)
    · right
      exact QuotientGroup.eq.mpr (hmem x c hx hcC hxN hcN)
  have hne : ((1 : A) : A ⧸ N) ≠ (c : A ⧸ N) := by
    intro h
    exact hcN (by simpa using QuotientGroup.eq.mp h)
  -- elements of `N` fix both cosets of `N` inside `C`
  have hfix (s : A) (hs : s ∈ N) :
      πN s ((1 : A) : A ⧸ N) = (1 : A) ∧ πN s (c : A ⧸ N) = c := by
    refine ⟨?_, ?_⟩
    · rw [hπN]
      exact QuotientGroup.eq.mpr (by simpa using inv_mem hs)
    · rw [hπN]
      rcases hcoset (s * c) (mul_mem (hNC hs) hcC) with h | h
      · exact absurd (by simpa using QuotientGroup.eq.mp h.symm) (fun h' : s * c ∈ N =>
          hcN (by simpa using mul_mem (inv_mem hs) h'))
      · exact h
  have hsupp (s : A) (hs : s ∈ N) :
      (πN s).support ⊆ Finset.univ \ {((1 : A) : A ⧸ N), (c : A ⧸ N)} := by
    intro q hq
    rw [Perm.mem_support] at hq
    simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
      true_and]
    rintro (rfl | rfl)
    · exact hq (hfix s hs).1
    · exact hq (hfix s hs).2
  have hcard : (Finset.univ \ {((1 : A) : A ⧸ N), (c : A ⧸ N)}).card = 4 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, cardN,
      Finset.card_pair hne]
  have hsupp4 (s : A) (hs : s ∈ N) : (πN s).support.card ≤ 4 :=
    (Finset.card_le_card (hsupp s hs)).trans hcard.le
  -- `t²` acts nontrivially on the cosets of `N`
  have ht2 : πN t ^ 2 ≠ 1 := by
    intro h
    apply hcore
    rw [normalCore_eq_ker, MonoidHom.mem_ker, map_pow]
    exact h
  have ho (g : A) {L : Subgroup A} (hg : orderOf g ∣ 8) [Fintype (A ⧸ L)] :
      orderOf (MulAction.toPermHom A (A ⧸ L) g) ∣ 8 :=
    (orderOf_map_dvd _ g).trans hg
  have signNt : sign (πN t) = -1 :=
    sign_four (ho t (by rw [hto])) (hsupp4 t ht) ht2
  -- `t` acts nontrivially on the cosets of `C`
  have hCt : πC t ≠ 1 := by
    intro h1
    apply ht2
    ext q
    induction q using QuotientGroup.induction_on with
    | H g =>
      have hg : g⁻¹ * t * g ∈ C := by
        have h := congrArg (fun σ : Perm (A ⧸ C) => σ (g : A ⧸ C)) h1
        simp only [hπC, Perm.coe_one, id_eq] at h
        have h' := QuotientGroup.eq.mp h
        simpa [mul_assoc] using inv_mem h'
      have hsq : (g⁻¹ * t * g) ^ 2 ∈ N := by
        have h := sq_mem_of_index_two hrel (⟨g⁻¹ * t * g, hg⟩ : C)
        exact mem_subgroupOf.mp h
      have he : (g⁻¹ * t * g) ^ 2 = g⁻¹ * t ^ 2 * g := by
        rw [sq, sq]; simp only [mul_assoc, mul_inv_cancel_left]
      rw [he] at hsq
      rw [← map_pow, Perm.coe_one, id_eq, hπN]
      exact QuotientGroup.eq.mpr (by simpa [mul_assoc] using inv_mem hsq)
  obtain ⟨signCt, -⟩ := sign_three cardC (ho t (by rw [hto])) hCt
  -- one of `w` and `t * w` is odd on the cosets of `C`
  obtain ⟨s, hsN, hs2, hsC⟩ : ∃ s ∈ N, s ^ 2 = 1 ∧ sign (πC s) = -1 := by
    by_cases h : sign (πC w) = -1
    · exact ⟨w, hw, hw2, h⟩
    · refine ⟨t * w, mul_mem ht hw, ?_, ?_⟩
      · have hw' : w⁻¹ = w := inv_eq_iff_mul_eq_one.mpr (by rw [← sq]; exact hw2)
        have h1 : w * t * w = t⁻¹ := by rw [hw'] at hinv; exact hinv
        calc (t * w) ^ 2 = t * (w * t * w) := by rw [sq]; simp only [mul_assoc]
          _ = 1 := by rw [h1, mul_inv_cancel]
      · rw [map_mul, map_mul, signCt]
        rcases Int.units_eq_one_or (sign (πC w)) with h' | h'
        · rw [h']; decide
        · exact absurd h' h
  -- `s` swaps the two other cosets of `C`, so it moves all four cosets of `N` outside `C`
  have hoS : orderOf (πC s) ∣ 8 :=
    ho s ((orderOf_dvd_of_pow_eq_one hs2).trans (by decide))
  have hCs : πC s ≠ 1 := by
    intro h
    rw [h, map_one] at hsC
    exact absurd hsC (by decide)
  have hsC2 := (sign_three cardC hoS hCs).2
  have hCfix : πC s ((1 : A) : A ⧸ C) = (1 : A) := by
    rw [hπC]
    exact QuotientGroup.eq.mpr (by simpa using inv_mem (hNC hsN))
  have hCsupp : (πC s).support = Finset.univ \ {((1 : A) : A ⧸ C)} := by
    apply Finset.eq_of_subset_of_card_le
    · intro q hq
      rw [Perm.mem_support] at hq
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
      rintro rfl
      exact hq hCfix
    · rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, cardC,
        Finset.card_singleton, hsC2]
  have hNs : (πN s).support = Finset.univ \ {((1 : A) : A ⧸ N), (c : A ⧸ N)} := by
    apply Finset.Subset.antisymm (hsupp s hsN)
    intro q hq
    induction q using QuotientGroup.induction_on with
    | H g =>
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
        true_and, not_or] at hq
      have hgC : g ∉ C := fun hg => (hcoset g hg).elim hq.1 hq.2
      have hmove : πC s (g : A ⧸ C) ≠ (g : A ⧸ C) := by
        rw [← Perm.mem_support, hCsupp]
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_singleton, true_and]
        intro h
        exact hgC (by simpa using QuotientGroup.eq.mp h.symm)
      rw [Perm.mem_support]
      intro h
      apply hmove
      rw [hπN] at h
      rw [hπC]
      exact QuotientGroup.eq.mpr (hNC (QuotientGroup.eq.mp h))
  have signNs : sign (πN s) = 1 := by
    rw [sign_of_involution ((orderOf_map_dvd _ s).trans (orderOf_dvd_of_pow_eq_one hs2)), hNs,
      hcard]
    decide
  exact hdep (sign.comp πC) (sign.comp πN) s t hsC signNs signCt signNt

end Paper60.SectionEight.ThirtySigns
