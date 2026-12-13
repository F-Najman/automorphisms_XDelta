import Paper60.Levels
import Mathlib.Data.Nat.Totient

/-!
# Point-count reduction for levels between 201 and 500

We compare the point-count gonality bound with twice the Hecke degree, clearing the
denominator. A finite check covers indices one, two and three. Monotonicity then
covers all higher indices.
-/

namespace Paper60.SectionSeven

/-- The point-count bound at the least prime away from the level is strictly
greater than twice the Hecke degree. -/
def pointCountBound (n i : ℕ) : Prop :=
  let p := Levels.leastMissingPrime n
  24 * (p + 1) * (p ^ 2 + 1) < (i * Levels.psi n) * (p - 1)

instance (n i : ℕ) : Decidable (pointCountBound n i) := by
  unfold pointCountBound
  infer_instance

theorem pointCountBound_mono {n i j : ℕ} (hij : i ≤ j) (h : pointCountBound n i) :
    pointCountBound n j :=
  h.trans_le <| Nat.mul_le_mul_right _ <| Nat.mul_le_mul_right _ hij

/-- Levels where the index-one point-count bound fails, omitting the multiples
of 105 that are prime to 11. -/
def smallLevelExceptionsIndexOne : List ℕ :=
  [201, 202, 203, 204, 205, 206, 207, 208, 209, 211, 212, 213, 214, 215, 216,
    217, 218, 219, 220, 221, 222, 223, 224, 225, 226, 227, 228, 229, 230, 232,
    233, 234, 235, 236, 237, 238, 239, 240, 241, 242, 243, 244, 245, 246, 247,
    248, 249, 250, 251, 252, 253, 254, 256, 257, 258, 259, 261, 262, 263, 264,
    265, 266, 267, 268, 269, 270, 271, 272, 274, 275, 276, 277, 278, 281, 282,
    283, 284, 287, 288, 289, 292, 293, 294, 295, 296, 298, 299, 300, 301, 302,
    304, 306, 307, 311, 312, 313, 314, 316, 317, 318, 319, 323, 324, 330, 331,
    336, 337, 342, 347, 348, 349, 353, 354, 359, 360, 366, 372, 378, 384, 390,
    396, 402, 408, 414, 426, 432, 438, 444, 450, 480]

/-- Levels where the index-two point-count bound fails, with the same omission. -/
def smallLevelExceptionsIndexTwo : List ℕ :=
  [204, 216, 222, 240, 270, 300]

/-- Pairs of level and index left over by the point-count check and the
separate level-105 case. -/
def smallLevelExceptions : List (ℕ × ℕ) :=
  (smallLevelExceptionsIndexOne.map fun n => (n, 1)) ++
    (smallLevelExceptionsIndexTwo.map fun n => (n, 2))

theorem smallLevelExceptions_counts :
    smallLevelExceptionsIndexOne.length = 130 ∧
      smallLevelExceptionsIndexTwo.length = 6 ∧ smallLevelExceptions.length = 136 := by
  decide +kernel

theorem smallLevelExceptions_nodup : smallLevelExceptions.Nodup := by
  decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
private theorem smallLevels_checked :
    ((List.range' 201 300).all fun n => decide (
      (n ∈ smallLevelExceptionsIndexOne ↔ ¬ (105 ∣ n ∧ ¬11 ∣ n) ∧ ¬pointCountBound n 1) ∧
      (n ∈ smallLevelExceptionsIndexTwo ↔ ¬ (105 ∣ n ∧ ¬11 ∣ n) ∧ ¬pointCountBound n 2) ∧
      (¬ (105 ∣ n ∧ ¬11 ∣ n) → pointCountBound n 3))) = true := by
  decide +kernel

/-- The enumeration is exact in the stated level range for all positive indices. -/
theorem mem_smallLevelExceptions_iff {n i : ℕ} (hlo : 200 < n) (hhi : n ≤ 500)
    (hi : 1 ≤ i) :
    (n, i) ∈ smallLevelExceptions ↔ ¬ (105 ∣ n ∧ ¬11 ∣ n) ∧ ¬pointCountBound n i := by
  have hn : n ∈ List.range' 201 300 := List.mem_range'_1.mpr ⟨by omega, by omega⟩
  obtain ⟨hOne, hTwo, hThree⟩ := of_decide_eq_true ((List.all_eq_true.mp smallLevels_checked) n hn)
  have hmem : (n, i) ∈ smallLevelExceptions ↔
      (n ∈ smallLevelExceptionsIndexOne ∧ i = 1) ∨
      (n ∈ smallLevelExceptionsIndexTwo ∧ i = 2) := by
    simp [smallLevelExceptions, Prod.mk.injEq, eq_comm, and_left_comm]
  rw [hmem]
  by_cases h1 : i = 1
  · subst i
    simpa using hOne
  by_cases h2 : i = 2
  · subst i
    simpa using hTwo
  simp only [h1, h2, and_false, or_self]
  exact ⟨False.elim, fun ⟨hm, hb⟩ => hb (pointCountBound_mono (by omega) (hThree hm))⟩

/-- For levels 201 through 500 and every positive index, the point count succeeds,
the level is a multiple of 105 prime to 11, or the pair appears in the list. -/
theorem smallLevels_reduction {n i : ℕ} (hlo : 200 < n) (hhi : n ≤ 500) (hi : 1 ≤ i) :
    pointCountBound n i ∨ (105 ∣ n ∧ ¬11 ∣ n) ∨ (n, i) ∈ smallLevelExceptions := by
  by_cases hb : pointCountBound n i
  · exact Or.inl hb
  by_cases hm : 105 ∣ n ∧ ¬11 ∣ n
  · exact Or.inr (Or.inl hm)
  exact Or.inr (Or.inr ((mem_smallLevelExceptions_iff hlo hhi hi).mpr ⟨hm, hb⟩))

/-- For proper intermediate subgroups, only the six pairs of index two remain. -/
theorem smallLevels_intermediate_reduction {n i : ℕ} (hlo : 200 < n) (hhi : n ≤ 500)
    (hi : 2 ≤ i) :
    pointCountBound n i ∨ (105 ∣ n ∧ ¬11 ∣ n) ∨
      (i = 2 ∧ n ∈ smallLevelExceptionsIndexTwo) := by
  rcases smallLevels_reduction hlo hhi (by omega : 1 ≤ i) with h | h | h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  simp only [smallLevelExceptions, List.mem_append, List.mem_map, Prod.mk.injEq] at h
  rcases h with ⟨m, hm, rfl, rfl⟩ | ⟨m, hm, rfl, rfl⟩
  · omega
  · exact Or.inr (Or.inr ⟨rfl, hm⟩)

/-- Divisibility by half the totient, necessary for signed subgroups, holds for
every listed pair. In particular it leaves the enumeration unchanged. -/
theorem dvd_half_totient_of_mem_smallLevelExceptions {n i : ℕ}
    (h : (n, i) ∈ smallLevelExceptions) : i ∣ n.totient / 2 := by
  have check : (smallLevelExceptions.all fun x => decide (x.2 ∣ x.1.totient / 2)) = true := by
    decide +kernel
  exact of_decide_eq_true ((List.all_eq_true.mp check) (n, i) h)

end Paper60.SectionSeven
