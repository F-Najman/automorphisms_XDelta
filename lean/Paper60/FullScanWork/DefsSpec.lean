import Paper60.FullScanTargets
import Paper60.FullScanWork.Defs
import Paper60.CMScanWork.DyadicValues

/-! # The computable local data agree with the frozen specifications -/

namespace Paper60.FullScanWork.DefsSpec

open Paper60.CMScanSpec Paper60.FullScanSpec Paper60.FullScanWork.Defs Finset

/-- Encoding of splitting types used by `Defs`. -/
def enc : Splitting → ℕ
  | .split => 0
  | .inert => 1
  | .ram => 2

theorem sumTo_eq (n : ℕ) (f : ℕ → ℕ) : sumTo n f = ∑ i ∈ range n, f i := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumTo, ih, sum_range_succ]

theorem rhoF_enc (p i : ℕ) (t : Splitting) : rhoF p i (enc t) = rho p i t := by
  cases i <;> cases t <;> simp [rhoF, rho, enc]

theorem multF_enc (j : ℕ) (t : Splitting) : multF j (enc t) = CMScanSpec.multiplicity j t := by
  rcases j with _ | _ | j <;> cases t <;> simp [multF, CMScanSpec.multiplicity, enc]

theorem localSumF_eq (p e δ : ℕ) (t : Splitting) (s : ℕ) :
    localSumF p e δ (enc t) s = localSum p e δ t s := by
  unfold localSumF localSum
  simp only [sumTo_eq, rhoF_enc, multF_enc]

theorem unramF_eq (p e s : ℕ) : unramF p e s = unram p e s := by
  unfold unramF unram
  rw [show (0:ℕ) = enc .split from rfl, localSumF_eq, show (1:ℕ) = enc .inert from rfl,
    localSumF_eq]

theorem oddTypesF_eq (p e : ℕ) : oddTypesF p e = oddTypes p e := rfl

/-- The odd local maximum as a maximum over the computable pairs. -/
theorem lam_odd_eq (p e : ℕ) (hp : p ≠ 2) :
    lam p e = (((lamPairs p e).map fun uv => (uv.1 : ℝ) + Real.sqrt p * uv.2).foldr max 0) := by
  unfold lam lamPairs oddPairs
  simp only [hp, ↓reduceIte, List.map_map, Function.comp_def, oddTypesF_eq]
  congr 1
  apply List.map_congr_left
  intro t _
  unfold oddTerm
  rw [unramF_eq, show (2:ℕ) = enc .ram from rfl, localSumF_eq]

theorem twoAF_eq (e u k : ℕ) : twoAF e u k = CMScanWork.DyadicValues.twoA e u k := by
  unfold twoAF CMScanWork.DyadicValues.twoA
  rw [unramF_eq, show (2:ℕ) = enc .ram from rfl, localSumF_eq]
  rfl

theorem twoCF_eq (e u k : ℕ) : twoCF e u k = CMScanWork.DyadicValues.twoC e u k := by
  unfold twoCF CMScanWork.DyadicValues.twoC
  rw [show (2:ℕ) = enc .ram from rfl, localSumF_eq, localSumF_eq]
  rfl

theorem twoTypesF_eq (e : ℕ) : twoTypesF e = twoTypes e := rfl

/-- The dyadic local maximum as a maximum over the computable pairs. -/
theorem lam_two_eq (e : ℕ) :
    lam 2 e = (((lamPairs 2 e).map fun uv => (uv.1 : ℝ) + Real.sqrt 8 * uv.2).foldr max 0) := by
  rw [CMScanWork.DyadicValues.lam_two_eq]
  unfold lamPairs twoPairs
  simp only [↓reduceIte, List.map_map, Function.comp_def, twoTypesF_eq, twoAF_eq, twoCF_eq]

theorem psiF_eq (p e : ℕ) : psiF p e = psiPP p e := rfl

/-- `∑_{k ≤ m} φ(p^k) = p^m`. -/
theorem sum_totient_pow {p : ℕ} (hp : p.Prime) (m : ℕ) :
    ∑ k ∈ range (m+1), Nat.totient (p^k) = p^m := by
  have h := Nat.sum_totient (p^m)
  rw [Nat.divisors_prime_pow hp, Finset.sum_map] at h
  simpa using h

theorem cuspsF_eq {p : ℕ} (hp : p.Prime) (e : ℕ) : cuspsF p e = cuspsPP p e := by
  unfold cuspsPP cuspsF
  rcases Nat.even_or_odd' e with ⟨m, rfl | rfl⟩
  · -- e = 2m
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · simp
    have h1 : 2 * m + 1 = (m + 1) + m := by ring
    rw [h1, sum_range_add]
    have hA : ∑ x ∈ range (m+1), Nat.totient (p ^ min x (2*m - x)) =
        ∑ x ∈ range (m+1), Nat.totient (p ^ x) := by
      apply sum_congr rfl; intro x hx
      rw [mem_range] at hx; rw [min_eq_left (by omega)]
    have hB : ∑ x ∈ range m, Nat.totient (p ^ min (m + 1 + x) (2*m - (m + 1 + x))) =
        ∑ x ∈ range m, Nat.totient (p ^ (m - 1 - x)) := by
      apply sum_congr rfl; intro x hx
      rw [mem_range] at hx; rw [min_eq_right (by omega)]; congr 2; omega
    rw [hA, hB, sum_range_reflect (fun x => Nat.totient (p ^ x)) m, sum_totient_pow hp]
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    rw [sum_totient_pow hp]
    have : ¬ (2 * (k+1) = 0) := by omega
    simp only [this, ↓reduceIte]
    have h2 : (2 * (k + 1)) % 2 = 0 := by omega
    have h3 : 2 * (k + 1) / 2 = k + 1 := by omega
    simp only [h2, h3, Nat.add_sub_cancel]
    norm_num
  · -- e = 2m+1
    have h1 : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by ring
    rw [h1, sum_range_add]
    have hA : ∑ x ∈ range (m+1), Nat.totient (p ^ min x (2*m + 1 - x)) =
        ∑ x ∈ range (m+1), Nat.totient (p ^ x) := by
      apply sum_congr rfl; intro x hx
      rw [mem_range] at hx; rw [min_eq_left (by omega)]
    have hB : ∑ x ∈ range (m+1), Nat.totient (p ^ min (m + 1 + x) (2*m + 1 - (m + 1 + x))) =
        ∑ x ∈ range (m+1), Nat.totient (p ^ (m + 1 - 1 - x)) := by
      apply sum_congr rfl; intro x hx
      rw [mem_range] at hx; rw [min_eq_right (by omega)]; congr 2; omega
    rw [hA, hB, sum_range_reflect (fun x => Nat.totient (p ^ x)) (m+1), sum_totient_pow hp]
    have h2 : (2 * m + 1) % 2 = 1 := by omega
    have h3 : (2 * m + 1) / 2 = m := by omega
    simp only [h2, h3, show ¬ (2*m+1 = 0) by omega, ↓reduceIte]
    ring

end Paper60.FullScanWork.DefsSpec
