import CheckScanTrivialHalf

/-! # Removing the level-nine term

The unrestricted count at primitive level nine is odd. Taking account of
the extra units shows that this level contributes no old copies at all.
-/

set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Paper60.OggPort.Trivial
open CMBridgeWork CMBridgeWork.DimensionBridge CMBridgeWork.IdealCharacters
open TauCeti CharacterHeckeWork CongruenceSubgroup FullScanWork
open FullScanWork.Fac69 FullScanWork.Disc69 FullScanWork.Check69
noncomputable section

variable {n : ℕ} [NeZero n]

private theorem split33 : splitType 3 3 = .ram := by
  have he : kroneckerSym (-(↑(3 : ℕ) : ℤ)) (3 : ℕ) = 0 := by
    rw [kroneckerSym_eq_zero_iff, Int.neg_gcd, Int.gcd_natCast_natCast]
    decide
  rw [splitType, he]; decide

private theorem e_zero (p : ℕ) (s : LocalSplit) : eLocal p s 0 (0,0) = 1 := by
  cases s <;> norm_num [eLocal, rLocal, vExp, unitIndex, Finset.sum_range_succ]

private theorem idealSum_nine (h9 : 9 ∣ n) : idealSum n 3 1 9 = 1 := by
  classical
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9
  have h3p : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three,h3,NeZero.ne _⟩
  let t : PF n := ⟨3,h3p⟩
  let a : PF n → ℕ × ℕ := fun p => if p.val = 3 then (1,0) else (0,0)
  have he : 2 ≤ n.factorization 3 :=
    (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_three (NeZero.ne n)).mp h9
  have ha : a ∈ tuples n 3 := by
    apply Fintype.mem_piFinset.mpr
    intro p
    by_cases hp : p.val = 3
    · simp [localIdeals, a, hp, split33, normExp, Nat.prime_three.factorization_self, he]
      omega
    · have hδ : (3 : ℕ).factorization p.val = 0 := by simp [Nat.prime_three.factorization, hp]
      cases hs : splitType 3 p <;> simp [localIdeals, a, hp, normExp, hδ]
  have hi : idealNorm n 3 a = 3 := by
    unfold idealNorm
    rw [Finset.prod_eq_single t]
    · change 3 ^ normExp (splitType 3 3) (a t) = 3
      rw [split33]
      rfl
    · intro p _ hp
      have hp' : p.val ≠ 3 := fun e => hp (Subtype.ext e)
      cases hs : splitType 3 p <;> simp [a, hp', normExp]
    · simp
  unfold idealSum
  rw [Finset.sum_eq_single_of_mem a ha]
  · have hc (p : ℕ) : condExp n 3 1 p = (3 : ℕ).factorization p := by
      simp [condExp, conductor_epsChar CMScore504.fund_three h3]
    rw [hi, ite_eq_left (by decide), Finset.prod_eq_single t]
    · change eLocal 3 (splitType 3 3) (condExp n 3 1 3) (1,0) = 1
      rw [split33, hc, Nat.prime_three.factorization_self]
      decide
    · intro p _ hp
      have hp' : p.val ≠ 3 := fun e => hp (Subtype.ext e)
      have hδ : (3 : ℕ).factorization p.val = 0 := by simp [Nat.prime_three.factorization, hp']
      rw [hc, hδ, show a p = (0,0) by simp [a, hp'], e_zero]
    · simp
  · intro b hb hne
    split
    · rename_i h
      have hbn : idealNorm n 3 b = 3 := by omega
      exfalso
      apply hne
      funext p
      have hv := factorization_idealNorm n 3 b p
      rw [hbn, dite_eq_left p.property] at hv
      change (3 : ℕ).factorization p.val = normExp (splitType 3 p.val) (b p) at hv
      have hm := Finset.mem_filter.mp (Fintype.mem_piFinset.mp hb p)
      have hs := (Finset.mem_product.mp hm.1).2
      rw [Finset.mem_range] at hs
      by_cases hp : p.val = 3
      · have ht : splitType 3 p = .ram := hp ▸ split33
        rw [ht, normExp] at hv
        rw [ht] at hs
        rw [hp, Nat.prime_three.factorization_self] at hv
        simp at hs
        exact Prod.ext (by simp [a, hp, hv]) (by simp [a, hp, hs])
      · have hδ : (3 : ℕ).factorization p.val = 0 := by simp [Nat.prime_three.factorization, hp]
        rw [hδ] at hv
        cases ht : splitType 3 p <;> simp only [ht, normExp] at hv hs <;>
          simp at hs <;> apply Prod.ext <;> simp [a, hp] <;> omega
    · rfl

theorem twice_three (h9 : 9 ∣ n) :
    2 * (Module.finrank ℂ (cmSubspaceBy n 1 3) : ℤ) + (n / 9).divisors.card ≤
      classNum 3 * ∏ p ∈ n.primeFactors, EFactor n 3 1 p := by
  classical
  have h3 : 3 ∣ n := dvd_trans (by decide : 3 ∣ 9) h9
  let L := {M : ℕ+ // (M : ℕ) ∣ n}
  let j : L := ⟨9, h9⟩
  have hj : j ∈ (Finset.univ : Finset L) := Finset.mem_univ _
  have hu (M : L) := twice_cmCount (Or.inl rfl) CMScore504.fund_three h3 M
  rw [natCast_finrank_cmSubspaceBy, ← sum_card_divisors_mul_idealSum h3 1,
    Finset.mul_sum, Finset.mul_sum, ← Finset.sum_erase_add _ _ hj, ← Finset.sum_erase_add _ _ hj,
    add_assoc]
  apply add_le_add
  · refine Finset.sum_le_sum fun M _ => ?_
    rw [mul_left_comm, mul_left_comm (classNum 3 : ℤ)]
    exact mul_le_mul_of_nonneg_left (hu M) (by positivity)
  · have hn : classNum 3 = 1 := CMScore504.classNum_three
    have hij : idealSum n 3 1 j.val = 1 := idealSum_nine h9
    have hz := hu j
    rw [hn, hij] at hz
    have hz' : cmCount n 1 3 j.val = 0 := by omega
    rw [hn, hij, hz']
    simp [j]

def corrected (n : ℕ) (fs : List (ℕ × ℕ)) (D : ℕ) : ℤ :=
  if D = 3 then (term fs D - (n / 9).divisors.card) / 2 else adjusted fs D

def nineCheck (n : ℕ) (fs : List (ℕ × ℕ)) : Prop :=
  n ≤ 10^7 ∧ 9 ∣ n ∧ facB n fs = true ∧ (discGen n fs).Nodup ∧
    24 * ((discGen n fs).map (corrected n fs)).sum < thrF n fs

instance (n : ℕ) (fs : List (ℕ × ℕ)) : Decidable (nineCheck n fs) := by
  unfold nineCheck
  infer_instance

theorem nine_bound (n : ℕ) [NeZero n] (fs : List (ℕ × ℕ)) (hc : nineCheck n fs) :
    2 * Module.finrank ℂ (cmSubspace n 1) + 1 < Analytic.genus (Gamma0 n) := by
  obtain ⟨hn, h9, hF, hnd, hlt⟩ := hc
  have hf := facB_sound hF
  have hw (D : ℕ) (hD : D ∈ discSet n) :
      (Module.finrank ℂ (cmSubspaceBy n 1 D) : ℤ) ≤ corrected n fs D := by
    unfold corrected
    split
    · subst D
      have hh := twice_three h9
      rw [term_eq hn hf hD] at hh
      omega
    · exact adjusted_bound hn hf hD
  have hu := by_sum_bound _ hf hnd hw
  have hg := Genus69.twelve_genus n
  rw [thr_eq hf] at hg
  omega

end
end Paper60.OggPort.Trivial

namespace Paper60.OggPort
open CMBridgeWork.DimensionBridge CongruenceSubgroup

theorem cm_trivial_288 :
    2 * Module.finrank ℂ (cmSubspace 288 1) + 1 < Analytic.genus (Gamma0 288) :=
  Trivial.nine_bound 288 [(2, 5), (3, 2)] (by decide +kernel)

#print axioms cm_trivial_288

theorem cm_trivial_432 :
    2 * Module.finrank ℂ (cmSubspace 432 1) + 1 < Analytic.genus (Gamma0 432) :=
  Trivial.nine_bound 432 [(2, 4), (3, 3)] (by decide +kernel)

#print axioms cm_trivial_432

end Paper60.OggPort
