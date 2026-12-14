import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.GroupTheory.IndexNormal
import Mathlib.Tactic.IntervalCases

/-! # Even permutations on three, five or nine modular cosets

A permutation of 2-power order on five letters cannot contain a four-cycle
if it is even. The corresponding obstruction on nine letters is an
eight-cycle.
-/

namespace Paper60.SectionEight.ThirtyCosets

open Equiv Equiv.Perm Subgroup

private theorem short_cycles {Y : Type*} [Fintype Y] [DecidableEq Y]
    (σ : Perm Y) (hs : sign σ = 1) (m : ℕ) (hm : m = 2 ∨ m = 4 ∨ m = 8)
    (hc : Fintype.card Y = m + 1) : m ∉ σ.cycleType := by
  intro h
  obtain ⟨s, he⟩ := Multiset.exists_cons_of_mem h
  have hb := sum_cycleType_le σ
  rw [hc, he, Multiset.sum_cons] at hb
  have hz : s = 0 := by
    by_contra hn
    obtain ⟨a, ha⟩ := Multiset.exists_mem_of_ne_zero hn
    have hl := Multiset.le_sum_of_mem ha
    have h2 := two_le_of_mem_cycleType (σ := σ) (n := a) (by rw [he]; simp [ha])
    omega
  rw [sign_of_cycleType, he, hz] at hs
  rcases hm with rfl | rfl | rfl <;> exact absurd hs (by decide)

theorem power {Y : Type*} [Fintype Y] [DecidableEq Y] (σ : Perm Y)
    (hs : sign σ = 1) (ho : orderOf σ ∣ 8) :
    (Fintype.card Y = 5 → σ ^ 2 = 1) ∧ (Fintype.card Y = 9 → σ ^ 4 = 1) := by
  have hb (m : ℕ) (h : m ∈ σ.cycleType) : m = 2 ∨ m = 4 ∨ m = 8 := by
    have hd := (dvd_of_mem_cycleType h).trans ho
    have hl := two_le_of_mem_cycleType h
    have hu := Nat.le_of_dvd (by decide : 0 < 8) hd
    interval_cases m <;> simp_all
  constructor
  · intro h
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
    intro m hm
    have hu := (Multiset.le_sum_of_mem hm).trans (sum_cycleType_le σ)
    have h4 := short_cycles σ hs 4 (.inr (.inl rfl)) h
    rcases hb m hm with rfl | rfl | rfl
    · exact dvd_refl _
    · contradiction
    · omega
  · intro h
    rw [← orderOf_dvd_iff_pow_eq_one, ← lcm_cycleType, Multiset.lcm_dvd]
    intro m hm
    have h8 := short_cycles σ hs 8 (.inr (.inr rfl)) h
    rcases hb m hm with rfl | rfl | rfl <;> first | decide | contradiction

variable {A : Type*} [Group A] [Finite A]

/-- If all permutation actions are even, elements of 2-power order
act trivially on any orbit of size three. -/
theorem mem_three_core (L : Subgroup A) (hi : L.index = 3) (u : A)
    (hu : orderOf u ∣ 32) (he : ∀ f : A →* ℤˣ, f u = 1) : u ∈ L.normalCore := by
  classical
  let Y := A ⧸ L
  let : Fintype Y := Fintype.ofFinite Y
  let f := MulAction.toPermHom A Y
  have hc : Fintype.card Y = 3 :=
    (Nat.card_eq_fintype_card (α := Y)).symm.trans (L.index_eq_card.symm.trans hi)
  have hn := short_cycles (f u) (he (sign.comp f)) 2 (.inl rfl) hc
  rw [normalCore_eq_ker, MonoidHom.mem_ker, ← cycleType_eq_zero]
  change (f u).cycleType = 0
  by_contra h
  obtain ⟨m, hm⟩ := Multiset.exists_mem_of_ne_zero h
  have hl := two_le_of_mem_cycleType hm
  have hb := (Multiset.le_sum_of_mem hm).trans (sum_cycleType_le (f u))
  have hd := (dvd_of_mem_cycleType hm).trans ((orderOf_map_dvd f u).trans hu)
  rcases (show m = 2 ∨ m = 3 by omega) with rfl | rfl <;> contradiction

theorem powers_in_core (M : Subgroup A) (t : A) (ht : orderOf t = 8)
    (he : ∀ f : A →* ℤˣ, f t = 1) :
    (M.index = 5 → t ^ 2 ∈ M.normalCore) ∧
    (M.index = 9 → t ^ 4 ∈ M.normalCore) := by
  classical
  let Y := A ⧸ M
  let : Fintype Y := Fintype.ofFinite Y
  let f := MulAction.toPermHom A Y
  have hp := power (f t) (he (sign.comp f)) ((orderOf_map_dvd f t).trans ht.dvd)
  have hc : Fintype.card Y = M.index :=
    (Nat.card_eq_fintype_card (α := Y)).symm.trans M.index_eq_card.symm
  rw [normalCore_eq_ker, MonoidHom.mem_ker, MonoidHom.mem_ker, map_pow, map_pow]
  exact ⟨fun h => hp.1 (hc.trans h), fun h => hp.2 (hc.trans h)⟩

/-- Nine distinct conjugates inside the normal core force it to have at
least sixteen elements when the point stabilizer has order 32. -/
theorem square_in_core (M : Subgroup A) (hM : Nat.card M = 32) {z : A}
    (hz : z ∈ M.normalCore) (hc : (centralizer {z}).index = 9)
    {t : A} (ht : t ∈ M) : t ^ 2 ∈ M.normalCore := by
  have hsub : conjugatesOf z ⊆ (M.normalCore : Set A) := by
    intro x hx
    obtain ⟨g, rfl⟩ := isConj_iff.mp hx
    exact Normal.conj_mem _ hz g
  have hl : 9 ≤ Nat.card M.normalCore := by
    change 9 ≤ Nat.card (M.normalCore : Set A)
    rw [← hc, index_centralizer_eq_ncard, Nat.card_coe_set_eq]
    exact Set.ncard_le_ncard hsub
  let S := M.normalCore.subgroupOf M
  have hmul := S.card_mul_index
  have hcard : Nat.card S = Nat.card M.normalCore :=
    Nat.card_congr (subgroupOfEquivOfLe M.normalCore_le).toEquiv
  rw [hcard, hM] at hmul
  have hu : S.index ≤ 3 := by
    have := Nat.mul_le_mul_right S.index hl
    omega
  have hd := S.index_dvd_card
  rw [hM] at hd
  change (⟨t,ht⟩ : M) ^ 2 ∈ S
  have hp := S.index_pos
  rcases (show S.index = 1 ∨ S.index = 2 ∨ S.index = 3 by omega) with h | h | h
  · rw [index_eq_one.mp h]
    trivial
  · exact sq_mem_of_index_two h _
  · rw [h] at hd
    contradiction

end Paper60.SectionEight.ThirtyCosets
