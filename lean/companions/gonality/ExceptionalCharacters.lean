import ExceptionalCusps
import Mathlib.NumberTheory.LegendreSymbol.Basic

/-! The even index-two subgroups of the unit group at the exceptional level 630. -/

namespace Paper60.ExceptionalCusps

private abbrev U := (ZMod 630)ˣ

private def sign3 (a : ZMod 3) : ℤ := if a = 1 then 1 else -1
private def sign5 (a : ZMod 5) : ℤ := if a ^ 2 = 1 then 1 else -1
private def sign7 (a : ZMod 7) : ℤ := if a = 1 ∨ a = 2 ∨ a = 4 then 1 else -1

private def res3 : ZMod 630 →+* ZMod 3 := ZMod.castHom (by decide) (ZMod 3)
private def res7 : ZMod 630 →+* ZMod 7 := ZMod.castHom (by decide) (ZMod 7)

private instance : Fact (Nat.Prime 3) := ⟨by decide⟩
private instance : Fact (Nat.Prime 5) := ⟨by decide⟩
private instance : Fact (Nat.Prime 7) := ⟨by decide⟩

private theorem image_unit_ne_zero {p : ℕ} [Nontrivial (ZMod p)]
    (r : ZMod 630 →+* ZMod p) (u : U) : r (u : ZMod 630) ≠ 0 :=
  (Units.map r.toMonoidHom u).ne_zero

private theorem sign3_mul : ∀ a b : ZMod 3, a ≠ 0 → b ≠ 0 →
    sign3 (a * b) = sign3 a * sign3 b := by decide +kernel
private theorem sign5_mul : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 →
    sign5 (a * b) = sign5 a * sign5 b := by decide +kernel
private theorem sign7_mul : ∀ a b : ZMod 7, a ≠ 0 → b ≠ 0 →
    sign7 (a * b) = sign7 a * sign7 b := by decide +kernel

/-- The quadratic character given by the reduction modulo 5. -/
def quadraticFive : U →* ℤ where
  toFun u := sign5 (reductionFive u)
  map_one' := by change sign5 (reductionFive 1) = 1; rw [map_one]; decide +kernel
  map_mul' u v := by
    change sign5 (reductionFive (↑u * ↑v)) = sign5 (reductionFive u) * sign5 (reductionFive v)
    rw [map_mul, sign5_mul _ _ (image_unit_ne_zero reductionFive u)
      (image_unit_ne_zero reductionFive v)]

/-- The product of the quadratic residue signs modulo 3 and modulo 7. -/
def quadraticTwentyOne : U →* ℤ where
  toFun u := sign3 (res3 u) * sign7 (res7 u)
  map_one' := by change sign3 (res3 1) * sign7 (res7 1) = 1; rw [map_one, map_one]; decide +kernel
  map_mul' u v := by
    change sign3 (res3 (↑u * ↑v)) * sign7 (res7 (↑u * ↑v)) =
      (sign3 (res3 u) * sign7 (res7 u)) * (sign3 (res3 v) * sign7 (res7 v))
    rw [map_mul, map_mul, sign3_mul _ _ (image_unit_ne_zero res3 u) (image_unit_ne_zero res3 v),
      sign7_mul _ _ (image_unit_ne_zero res7 u) (image_unit_ne_zero res7 v)]
    ac_rfl

/-- The product of the preceding two quadratic characters. -/
def quadraticOneHundredFive : U →* ℤ := quadraticFive * quadraticTwentyOne

abbrev deltaTwentyOne := quadraticTwentyOne.ker
abbrev deltaOneHundredFive := quadraticOneHundredFive.ker

theorem deltaFive_eq_quadraticFive_ker : deltaFive = quadraticFive.ker := by
  ext u
  change reductionFive (u : ZMod 630) ^ 2 = 1 ↔ sign5 (reductionFive u) = 1
  unfold sign5
  split <;> simp_all


private theorem sign_eq_quadraticChar {p : ℕ} [Fact p.Prime] (s : ZMod p → ℤ)
    (hs : ∀ a ≠ 0, s a = 1 ∨ s a = -1)
    (hsq : ∀ a ≠ 0, s a = 1 ↔ ∃ b : ZMod p, a = b * b)
    {a : ZMod p} (ha : a ≠ 0) : s a = quadraticChar (ZMod p) a := by
  have heq : s a = 1 ↔ quadraticChar (ZMod p) a = 1 :=
    (hsq a ha).trans (quadraticChar_one_iff_isSquare ha).symm
  rcases hs a ha with h | h
  · exact h.trans (heq.mp h).symm
  · rcases quadraticChar_dichotomy ha with h' | h'
    · have h₁ := heq.mpr h'
      omega
    · exact h.trans h'.symm

/-- The five-factor sign is the Legendre symbol of the unit representative modulo 5. -/
theorem quadraticFive_eq_legendreSym (u : U) :
    quadraticFive u = legendreSym 5 (u : ZMod 630).val := by
  unfold legendreSym
  have heq : reductionFive u = ((u : ZMod 630).val : ZMod 5) := by
    rw [← map_natCast reductionFive, ZMod.natCast_zmod_val]
  rw [Int.cast_natCast, ← heq]
  exact sign_eq_quadraticChar sign5 (by decide +kernel) (by decide +kernel)
    (image_unit_ne_zero reductionFive u)

/-- The twenty-one-factor sign is the product of the Legendre symbols modulo 3 and 7. -/
theorem quadraticTwentyOne_eq_legendreSym (u : U) :
    quadraticTwentyOne u =
      legendreSym 3 (u : ZMod 630).val * legendreSym 7 (u : ZMod 630).val := by
  unfold legendreSym
  have h3 : res3 u = ((u : ZMod 630).val : ZMod 3) := by
    rw [← map_natCast res3, ZMod.natCast_zmod_val]
  have h7 : res7 u = ((u : ZMod 630).val : ZMod 7) := by
    rw [← map_natCast res7, ZMod.natCast_zmod_val]
  rw [Int.cast_natCast, Int.cast_natCast, ← h3, ← h7]
  change sign3 (res3 u) * sign7 (res7 u) = _
  rw [sign_eq_quadraticChar sign3 (by decide +kernel) (by decide +kernel)
      (image_unit_ne_zero res3 u),
    sign_eq_quadraticChar sign7 (by decide +kernel) (by decide +kernel)
      (image_unit_ne_zero res7 u)]

private def a : U := ⟨17, 593, by decide +kernel, by decide +kernel⟩
private def b : U := ⟨19, 199, by decide +kernel, by decide +kernel⟩

private theorem five_a : quadraticFive a = -1 := by decide +kernel
private theorem five_b : quadraticFive b = 1 := by decide +kernel
private theorem twentyOne_a : quadraticTwentyOne a = 1 := by decide +kernel
private theorem twentyOne_b : quadraticTwentyOne b = -1 := by decide +kernel
private theorem five_even : quadraticFive (-1) = 1 := by decide +kernel
private theorem twentyOne_even : quadraticTwentyOne (-1) = 1 := by decide +kernel

private theorem unit_signs (f : U →* ℤ) (u : U) : f u = 1 ∨ f u = -1 := by
  exact Int.isUnit_iff.mp ((Group.isUnit u).map f)

private theorem index_ker_eq_two (f : U →* ℤ) {w : U} (hw : f w = -1) :
    f.ker.index = 2 := by
  apply Subgroup.index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨w, by simp [MonoidHom.mem_ker, hw], ?_⟩
  intro u
  rcases unit_signs f u with h | h
  · exact Or.inr h
  · exact Or.inl (by simp [MonoidHom.mem_ker, map_mul, h, hw])

private theorem square_classes_certificate : ∀ x : ZMod 630,
    x.val.Coprime 630 → sign5 (reductionFive x) = 1 →
    sign3 (res3 x) * sign7 (res7 x) = 1 →
    ∃ y : ZMod 630, x = y ^ 2 ∨ x = -(y ^ 2) := by
  decide +kernel

private theorem common_kernel_le (H : Subgroup U) (hH : H.index = 2)
    (hneg : (-1 : U) ∈ H) {u : U}
    (h5 : quadraticFive u = 1) (h21 : quadraticTwentyOne u = 1) : u ∈ H := by
  have hc : (u : ZMod 630).val.Coprime 630 := by
    apply (ZMod.isUnit_iff_coprime _ _).mp
    rw [ZMod.natCast_zmod_val]
    exact u.isUnit
  obtain ⟨y, hy | hy⟩ := square_classes_certificate u hc h5 h21
  · have hy' : IsUnit y := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (hy ▸ u.isUnit)
    obtain ⟨v, rfl⟩ := hy'
    have h : u = v ^ 2 := Units.ext hy
    exact h ▸ H.sq_mem_of_index_two hH v
  · have hy' : IsUnit y := (isUnit_pow_iff (by decide : (2 : ℕ) ≠ 0)).mp (by
      have h := u.isUnit.neg
      rwa [hy, neg_neg] at h)
    obtain ⟨v, rfl⟩ := hy'
    have h : u = (-1 : U) * v ^ 2 := Units.ext (by simpa using hy)
    exact h ▸ H.mul_mem hneg (H.sq_mem_of_index_two hH v)

private def representative (u : U) : U :=
  (if quadraticFive u = 1 then 1 else a) * (if quadraticTwentyOne u = 1 then 1 else b)

private theorem representative_signs (u : U) :
    quadraticFive (representative u) = quadraticFive u ∧
      quadraticTwentyOne (representative u) = quadraticTwentyOne u := by
  rcases unit_signs quadraticFive u with h5 | h5 <;>
    rcases unit_signs quadraticTwentyOne u with h21 | h21 <;>
    simp [representative, h5, h21, five_a, five_b, twentyOne_a, twentyOne_b]

private theorem mem_iff_representative (H : Subgroup U) (hH : H.index = 2)
    (hneg : (-1 : U) ∈ H) (u : U) : u ∈ H ↔ representative u ∈ H := by
  let r := representative u
  change u ∈ H ↔ r ∈ H
  have hsign (f : U →* ℤ) (hf : f r = f u) : f (u * r⁻¹) = 1 := by
    rw [map_mul, ← hf, ← map_mul, mul_inv_cancel, map_one]
  have hr := representative_signs u
  have hm := common_kernel_le H hH hneg (hsign quadraticFive hr.1)
    (hsign quadraticTwentyOne hr.2)
  exact (H.mul_mem_iff_of_index_two hH).mp hm |>.trans H.inv_mem_iff

private theorem kernels_agree_of_representatives (H K : Subgroup U)
    (hH : H.index = 2) (hK : K.index = 2)
    (hHneg : (-1 : U) ∈ H) (hKneg : (-1 : U) ∈ K)
    (ha : a ∈ H ↔ a ∈ K) (hb : b ∈ H ↔ b ∈ K) : H = K := by
  ext u
  rw [mem_iff_representative H hH hHneg, mem_iff_representative K hK hKneg, representative]
  split <;> split
  · simp
  · simpa only [one_mul] using hb
  · simpa only [mul_one] using ha
  · rw [H.mul_mem_iff_of_index_two hH, K.mul_mem_iff_of_index_two hK, ha, hb]

theorem quadraticFive_ker_index : quadraticFive.ker.index = 2 := index_ker_eq_two _ five_a
theorem deltaTwentyOne_index : deltaTwentyOne.index = 2 := index_ker_eq_two _ twentyOne_b
theorem deltaOneHundredFive_index : deltaOneHundredFive.index = 2 :=
  index_ker_eq_two _ (show quadraticFive a * quadraticTwentyOne a = -1 by rw [five_a, twentyOne_a, mul_one])

theorem neg_one_mem_deltaTwentyOne : (-1 : U) ∈ deltaTwentyOne := twentyOne_even
theorem neg_one_mem_deltaOneHundredFive : (-1 : U) ∈ deltaOneHundredFive := by
  change quadraticFive (-1) * quadraticTwentyOne (-1) = 1
  rw [five_even, twentyOne_even, mul_one]

/-- Every subgroup of index two containing the sign is one of these three kernels, and each
listed kernel has index two and contains the sign. -/
theorem index_two_subgroups_containing_neg_one (H : Subgroup U) :
    H.index = 2 ∧ (-1 : U) ∈ H ↔ H = deltaFive ∨ H = deltaTwentyOne ∨ H = deltaOneHundredFive := by
  rw [deltaFive_eq_quadraticFive_ker]
  constructor
  · rintro ⟨hH, hneg⟩
    by_cases ha : a ∈ H <;> by_cases hb : b ∈ H
    · exfalso
      have htop : H = ⊤ := by
        apply top_unique
        intro u _
        apply (mem_iff_representative H hH hneg u).mpr
        unfold representative
        split <;> split <;> simp [ha, hb, H.mul_mem ha hb]
      rw [htop, Subgroup.index_top] at hH
      omega
    · right
      left
      apply kernels_agree_of_representatives H _ hH deltaTwentyOne_index hneg twentyOne_even
      · exact iff_of_true ha twentyOne_a
      · exact iff_of_false hb (by change quadraticTwentyOne b ≠ 1; rw [twentyOne_b]; decide)
    · left
      apply kernels_agree_of_representatives H _ hH quadraticFive_ker_index hneg five_even
      · exact iff_of_false ha (by change quadraticFive a ≠ 1; rw [five_a]; decide)
      · exact iff_of_true hb five_b
    · right
      right
      apply kernels_agree_of_representatives H _ hH deltaOneHundredFive_index hneg
        neg_one_mem_deltaOneHundredFive
      · exact iff_of_false ha (by
          change quadraticFive a * quadraticTwentyOne a ≠ 1
          rw [five_a, twentyOne_a]
          decide)
      · exact iff_of_false hb (by
          change quadraticFive b * quadraticTwentyOne b ≠ 1
          rw [five_b, twentyOne_b]
          decide)
  · rintro (rfl | rfl | rfl)
    · exact ⟨quadraticFive_ker_index, five_even⟩
    · exact ⟨deltaTwentyOne_index, neg_one_mem_deltaTwentyOne⟩
    · exact ⟨deltaOneHundredFive_index, neg_one_mem_deltaOneHundredFive⟩

theorem quadraticOneHundredFive_eq_legendreSym (u : U) :
    quadraticOneHundredFive u = legendreSym 5 (u : ZMod 630).val *
      (legendreSym 3 (u : ZMod 630).val * legendreSym 7 (u : ZMod 630).val) := by
  change quadraticFive u * quadraticTwentyOne u = _
  rw [quadraticFive_eq_legendreSym, quadraticTwentyOne_eq_legendreSym]

theorem exceptional_index_two_subgroups_pairwise_ne :
    deltaFive ≠ deltaTwentyOne ∧ deltaFive ≠ deltaOneHundredFive ∧
      deltaTwentyOne ≠ deltaOneHundredFive := by
  rw [deltaFive_eq_quadraticFive_ker]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have hm : a ∈ quadraticFive.ker := h ▸ (show a ∈ deltaTwentyOne from twentyOne_a)
    change quadraticFive a = 1 at hm
    rw [five_a] at hm
    omega
  · intro h
    have hm : b ∈ deltaOneHundredFive := h ▸ (show b ∈ quadraticFive.ker from five_b)
    change quadraticFive b * quadraticTwentyOne b = 1 at hm
    rw [five_b, twentyOne_b, one_mul] at hm
    omega
  · intro h
    have hm : a ∈ deltaOneHundredFive := h ▸ (show a ∈ deltaTwentyOne from twentyOne_a)
    change quadraticFive a * quadraticTwentyOne a = 1 at hm
    rw [five_a, twentyOne_a, mul_one] at hm
    omega

/-- A character on units modulo 630 is determined by reduction modulo `m` if it is
constant on the classes of integer representatives modulo `m`. -/
def determinedByReduction (f : U →* ℤ) (m : ℕ) : Prop :=
  ∀ u v : U, (u : ZMod 630).val ≡ (v : ZMod 630).val [MOD m] → f u = f v

private theorem residue_eq_of_modEq {p m : ℕ} (hpm : p ∣ m) (r : ZMod 630 →+* ZMod p)
    {u v : U} (h : (u : ZMod 630).val ≡ (v : ZMod 630).val [MOD m]) :
    r (u : ZMod 630) = r (v : ZMod 630) := by
  have heq := (ZMod.natCast_eq_natCast_iff _ _ p).mpr (Nat.ModEq.of_dvd hpm h)
  simpa only [← map_natCast r, ZMod.natCast_zmod_val] using heq

private theorem needed_prime {m p e k : ℕ} (hm : m ∣ 630) (hp : p.Prime)
    (hfactor : p ^ e * k = 630) {f : U →* ℤ} (hf : determinedByReduction f m)
    (w : U) (hw : (w : ZMod 630).val ≡ (1 : ZMod 630).val [MOD k])
    (hs : f w ≠ 1) : p ∣ m := by
  by_contra hn
  have hcop : m.Coprime (p ^ e) :=
    ((hp.coprime_iff_not_dvd.mpr hn).symm).pow_right e
  have hmk : m ∣ k := hcop.dvd_of_dvd_mul_left (hfactor ▸ hm)
  exact hs ((hf w 1 (Nat.ModEq.of_dvd hmk hw)).trans (map_one f))

private def witness3 : U := ZMod.unitOfCoprime 71 (by decide)
private def witness5 : U := ZMod.unitOfCoprime 127 (by decide)
private def witness7 : U := ZMod.unitOfCoprime 181 (by decide)

/-- Among divisors of 630, exactly the multiples of 5 determine the five-factor character. -/
theorem quadraticFive_reduction_iff {m : ℕ} (hm : m ∣ 630) :
    determinedByReduction quadraticFive m ↔ 5 ∣ m := by
  constructor
  · intro hf
    exact needed_prime (e := 1) (k := 126) hm (by decide) (by decide)
      hf witness5 (by decide +kernel) (by decide +kernel)
  · intro hd u v h
    change sign5 (reductionFive u) = sign5 (reductionFive v)
    rw [residue_eq_of_modEq hd reductionFive h]

/-- Among divisors of 630, exactly the multiples of 21 determine the 3-and-7 character. -/
theorem quadraticTwentyOne_reduction_iff {m : ℕ} (hm : m ∣ 630) :
    determinedByReduction quadraticTwentyOne m ↔ 21 ∣ m := by
  constructor
  · intro hf
    have h3 : 3 ∣ m := needed_prime (e := 2) (k := 70) hm (by decide)
      (by decide) hf witness3 (by decide +kernel) (by decide +kernel)
    have h7 : 7 ∣ m := needed_prime (e := 1) (k := 90) hm (by decide)
      (by decide) hf witness7 (by decide +kernel) (by decide +kernel)
    exact (show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd h3 h7
  · intro hd u v h
    change sign3 (res3 u) * sign7 (res7 u) = sign3 (res3 v) * sign7 (res7 v)
    rw [residue_eq_of_modEq ((show 3 ∣ 21 by decide).trans hd) res3 h,
      residue_eq_of_modEq ((show 7 ∣ 21 by decide).trans hd) res7 h]

/-- Among divisors of 630, exactly the multiples of 105 determine the product character. -/
theorem quadraticOneHundredFive_reduction_iff {m : ℕ} (hm : m ∣ 630) :
    determinedByReduction quadraticOneHundredFive m ↔ 105 ∣ m := by
  constructor
  · intro hf
    have h3 : 3 ∣ m := needed_prime (e := 2) (k := 70) hm (by decide)
      (by decide) hf witness3 (by decide +kernel) (by decide +kernel)
    have h5 : 5 ∣ m := needed_prime (e := 1) (k := 126) hm (by decide)
      (by decide) hf witness5 (by decide +kernel) (by decide +kernel)
    have h7 : 7 ∣ m := needed_prime (e := 1) (k := 90) hm (by decide)
      (by decide) hf witness7 (by decide +kernel) (by decide +kernel)
    exact (show Nat.Coprime 5 21 by decide).mul_dvd_of_dvd_of_dvd h5
      ((show Nat.Coprime 3 7 by decide).mul_dvd_of_dvd_of_dvd h3 h7)
  · intro hd u v h
    change quadraticFive u * quadraticTwentyOne u = quadraticFive v * quadraticTwentyOne v
    rw [((quadraticFive_reduction_iff hm).mpr ((show 5 ∣ 105 by decide).trans hd)) u v h,
      ((quadraticTwentyOne_reduction_iff hm).mpr ((show 21 ∣ 105 by decide).trans hd)) u v h]

#print axioms deltaFive_eq_quadraticFive_ker
#print axioms quadraticFive_eq_legendreSym
#print axioms quadraticTwentyOne_eq_legendreSym
#print axioms index_two_subgroups_containing_neg_one
#print axioms quadraticOneHundredFive_eq_legendreSym
#print axioms exceptional_index_two_subgroups_pairwise_ne
#print axioms quadraticFive_reduction_iff
#print axioms quadraticTwentyOne_reduction_iff
#print axioms quadraticOneHundredFive_reduction_iff

end Paper60.ExceptionalCusps
