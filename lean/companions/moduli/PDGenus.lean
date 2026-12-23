import CheckEightMasks

/-! Exact genus evaluation on signed subgroup masks, with sparse cusp kernels. -/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency.types false

namespace Paper60.OggPort.Scan.Exact

open Paper60.IndependentWork.GenusEnumeration

private theorem countRange_eq (n : ℕ) (p : ℕ → Bool) :
    (List.range n).countP p = ((Finset.range n).filter (fun x => p x = true)).card := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.Nodup.filter _ List.nodup_range)]
  congr 1
  ext x
  simp

private def totientFast (n : ℕ) : ℕ :=
  (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, (p - 1)

private theorem totientFast_eq (n : ℕ) : totientFast n = n.totient :=
  (Nat.totient_eq_div_primeFactors_mul n).symm

private def divisorList (n : ℕ) : List ℕ :=
  (List.range' 1 n).filter fun g => n % g == 0

private theorem divisorList_nodup (n : ℕ) : (divisorList n).Nodup :=
  (List.nodup_range' 1).filter _

private theorem divisorList_toFinset (n : ℕ) : (divisorList n).toFinset = n.divisors := by
  ext g
  simp only [divisorList, List.mem_toFinset, List.mem_filter, List.mem_range'_1,
    beq_iff_eq, ← Nat.dvd_iff_mod_eq_zero, Nat.mem_divisors]
  constructor
  · rintro ⟨⟨hg,hgn⟩,hd⟩
    exact ⟨hd, by omega⟩
  · rintro ⟨hd,hn⟩
    have := Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd
    have := Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
    exact ⟨⟨by omega,by omega⟩,hd⟩

/-- The residues in the cusp kernel are a single progression of step `lcm (n/g) g`. -/
private def cuspKernel (n m g : ℕ) : ℕ :=
  let step := (n / g).lcm g
  (List.range' (1 % step) (n / step + 1) step).countP fun x => x < n && m.testBit x

private theorem cuspKernel_eq (n m g : ℕ) (hg : g ∈ n.divisors) :
    cuspKernel n m g = kerB n m g := by
  have hn := Nat.pos_of_ne_zero (Nat.mem_divisors.mp hg).2
  have hd := (Nat.mem_divisors.mp hg).1
  have hgp := Nat.pos_of_dvd_of_pos hd hn
  let step := (n / g).lcm g
  have hstep : 0 < step :=
    Nat.pos_of_ne_zero (Nat.lcm_ne_zero (Nat.div_pos (Nat.le_of_dvd hn hd) hgp).ne' hgp.ne')
  unfold cuspKernel kerB
  change (List.range' (1 % step) (n / step + 1) step).countP (fun x => x < n && m.testBit x) = _
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (List.Nodup.filter _ (List.nodup_range' step hstep))]
  congr 1
  ext x
  simp only [List.mem_toFinset, List.mem_filter, List.mem_range', Bool.and_eq_true,
    decide_eq_true_eq, Finset.mem_filter, Finset.mem_range, beq_iff_eq]
  change ((∃ k, k < n / step + 1 ∧ x = 1 % step + step * k) ∧ x < n ∧ m.testBit x = true) ↔
    x < n ∧ m.testBit x = true ∧ (x ≡ 1 [MOD n / g] ∧ x ≡ 1 [MOD g])
  rw [Nat.modEq_and_modEq_iff_modEq_lcm]
  constructor
  · rintro ⟨⟨k, -, rfl⟩, hlt, hset⟩
    refine ⟨hlt, hset, ?_⟩
    change (1 % step + step * k) % step = 1 % step
    simp [Nat.add_mul_mod_self_left]
  · rintro ⟨hlt, hset, hmod⟩
    refine ⟨⟨x / step, Nat.lt_succ_of_le (Nat.div_le_div_right hlt.le), ?_⟩, hlt, hset⟩
    change x % step = 1 % step at hmod
    rw [← hmod, Nat.mod_add_div]

private def cusps (n m s : ℕ) : ℕ :=
  ((divisorList n).map fun g =>
    (totientFast (n / g) * totientFast g) / (s / cuspKernel n m g)).sum

private theorem cusps_eq (n m s : ℕ) : cusps n m s = cuspB n m s := by
  rw [cusps, cuspB, ← List.sum_toFinset _ (divisorList_nodup n), divisorList_toFinset]
  exact Finset.sum_congr rfl fun g hg => by rw [totientFast_eq, totientFast_eq, cuspKernel_eq n m g hg]

private def orderTwo (n m : ℕ) : ℕ :=
  if n % 4 = 0 then 0 else
    (List.range n).countP fun x => m.testBit x && (x * x + 1) % n == 0

private theorem orderTwo_eq (n m : ℕ) : orderTwo n m = e2B n m := by
  unfold orderTwo e2B
  split
  · rename_i h
    symm
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hmod := (Finset.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hmod
    have hz : ((x * x + 1 : ℕ) : ZMod 4) = 0 := by
      exact natCast_eq_zero_iff_mod.mpr
        (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mod_eq_zero
          (hmod.2))))
    push_cast at hz
    exact (by decide : ∀ x : ZMod 4, x * x + 1 ≠ 0) _ hz
  · rw [countRange_eq]

private def orderThree (n m : ℕ) : ℕ :=
  if n % 9 = 0 then 0 else
    (List.range n).countP fun x => m.testBit x && (x * x - x + 1) % n == 0

private theorem orderThree_eq (n m : ℕ) : orderThree n m = e3B n m := by
  unfold orderThree e3B
  split
  · rename_i h
    symm
    rw [Finset.card_eq_zero]
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro x hx
    have hmod := (Finset.mem_filter.mp hx).2
    simp only [Bool.and_eq_true, beq_iff_eq] at hmod
    have hz : ((x * x - x + 1 : ℕ) : ZMod 9) = 0 := by
      exact natCast_eq_zero_iff_mod.mpr
        (Nat.mod_eq_zero_of_dvd ((Nat.dvd_of_mod_eq_zero h).trans (Nat.dvd_of_mod_eq_zero
          (hmod.2))))
    rw [Nat.cast_add, Nat.cast_sub (Nat.le_mul_self _), Nat.cast_mul, Nat.cast_one] at hz
    exact (by decide : ∀ x : ZMod 9, x * x - x + 1 ≠ 0) _ hz
  · rw [countRange_eq]

/-- The compact modular curve genus, computed on a signed subgroup mask. -/
def genus (n m s : ℕ) : ℕ :=
  let i := totientFast n / s
  let psi := n * (∏ p ∈ n.primeFactors, (p + 1)) / ∏ p ∈ n.primeFactors, p
  (12 + psi * i - (3 * (orderTwo n m * i) + 4 * (orderThree n m * i) + 6 * cusps n m s)) / 12

theorem genus_eq {N m : ℕ} [NeZero N] (hv : validB N m = true) :
    genus N m (sizeB N m) = Analytic.genus (gammaDelta N (maskSub m hv)) := by
  rw [← Kernel.genusB_eq hv]
  unfold genus Kernel.genusB psiB
  dsimp only
  rw [totientFast_eq, primesB_eq, orderTwo_eq, orderThree_eq, cusps_eq]

#print axioms genus_eq

end Paper60.OggPort.Scan.Exact
