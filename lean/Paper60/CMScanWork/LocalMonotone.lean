import Paper60.CMScanTargets

/-! # LocalMonotone

The local sum `localSum p e δ τ s` is antitone in the lower conductor cutoff `s`:
raising the cutoff only switches summands off, and every summand is a natural number. -/

namespace Paper60.CMScanWork.LocalMonotone

open Paper60.CMScanSpec

/-- Termwise comparison: the summand for cutoff `t` is at most the summand for cutoff `s ≤ t`. -/
theorem summand_le {p e δ s t : ℕ} (hst : s ≤ t) (τ : Splitting) (i j : ℕ) :
    (if δ+2*i+j ≤ e ∧ t ≤ i+j then rho p i τ * multiplicity j τ * (e-δ-2*i-j+1) else 0) ≤
    (if δ+2*i+j ≤ e ∧ s ≤ i+j then rho p i τ * multiplicity j τ * (e-δ-2*i-j+1) else 0) := by
  split_ifs with h h'
  · exact le_rfl
  · exact absurd ⟨h.1, le_trans hst h.2⟩ h'
  · exact Nat.zero_le _
  · exact le_rfl

/-- Antitonicity of the local sum in the cutoff. -/
theorem localSum_antitone (p e δ : ℕ) (τ : Splitting) {s t : ℕ} (hst : s ≤ t) :
    localSum p e δ τ t ≤ localSum p e δ τ s := by
  unfold localSum
  exact Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => summand_le hst τ i j

/-- Dropping the cutoff to zero gives the largest local sum. -/
theorem localSum_le_zero (p e δ : ℕ) (τ : Splitting) (s : ℕ) :
    localSum p e δ τ s ≤ localSum p e δ τ 0 :=
  localSum_antitone p e δ τ (Nat.zero_le s)

/-- Real-valued form of antitonicity. -/
theorem localSum_antitone_real (p e δ : ℕ) (τ : Splitting) {s t : ℕ} (hst : s ≤ t) :
    (localSum p e δ τ t : ℝ) ≤ (localSum p e δ τ s : ℝ) := by
  exact_mod_cast localSum_antitone p e δ τ hst

/-- `unram` is antitone in the cutoff. -/
theorem unram_antitone (p e : ℕ) {s t : ℕ} (hst : s ≤ t) : unram p e t ≤ unram p e s := by
  unfold unram
  exact max_le_max (localSum_antitone p e 0 _ hst) (localSum_antitone p e 0 _ hst)

theorem unram_le_zero (p e s : ℕ) : unram p e s ≤ unram p e 0 :=
  unram_antitone p e (Nat.zero_le s)

theorem result : Paper60.CMScanSpec.Goal.LocalMonotone :=
  fun p e δ _ _ hst τ => localSum_antitone p e δ τ hst

end Paper60.CMScanWork.LocalMonotone
